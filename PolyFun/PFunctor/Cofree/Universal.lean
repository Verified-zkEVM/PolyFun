/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.PFunctor.Cofree.Polynomial
public import PolyFun.PFunctor.Comonoid.Category

/-!
# The universal property of the cofree polynomial comonoid

For a polynomial `P`, the cofree comonoid `CofreeP.comonoid P` is right
adjoint to the carrier-forgetful functor from polynomial comonoids. Concretely,
a lens from a comonoid carrier to `P` extends uniquely to a retrofunctor into
the cofree comonoid. A retrofunctor is a comonoid morphism, `PFunctor.Comonoid.Hom`. Use the
extension to build a map into the cofree comonoid from one step of behaviour: the extension
unfolds the step lens at every object of the comonoid.

## Main definitions

* `PFunctor.CofreeP.cogenerator`: the one-layer projection `CofreeP P ⇆ P`.
* `PFunctor.CofreeP.unfoldLens`: the lens into `CofreeP P` obtained by coiterating a lens
  `C.carrier ⇆ P`.
* `PFunctor.CofreeP.extend`: the retrofunctor into the cofree comonoid that extends a lens.
* `PFunctor.CofreeP.restrict`: the lens `C.carrier ⇆ P` of a retrofunctor into the cofree
  comonoid.
* `PFunctor.CofreeP.homEquiv`: retrofunctors into the cofree comonoid are equivalent to lenses
  into `P`.

## Main statements

* `PFunctor.CofreeP.restrict_extend`, `PFunctor.CofreeP.extend_restrict`: `extend` and
  `restrict` are inverse to each other.
* `PFunctor.CofreeP.hom_ext_cogenerator`: two retrofunctors into the cofree comonoid are equal
  when their one-layer projections agree.
* `PFunctor.CofreeP.homEquiv_naturality_left`, `PFunctor.CofreeP.homEquiv_naturality_right`:
  `homEquiv` is natural in the source comonoid and in the generator polynomial.

## Implementation notes

This file packages the adjunction at the hom-set level. It does not install a
bundled `CategoryTheory.Adjunction` between the category of polynomial comonoids
and `LensCat` (`PFunctor/Category.lean`).

Coiteration (`unfoldShape`, `unfoldLens`) is polymorphic in the universes of the comonoid `C`.
The retrofunctor forms (`extend`, `restrict`, `homEquiv`) take `C` in the universe pair
`max uA uB` of `CofreeP.comonoid P`, because `Comonoid.Hom` relates two comonoids in the same
universe pair.

## References

Niu and Spivak [NS24]; see `REFERENCES.md`.
-/

@[expose] public section

universe uA uB uA₂ uB₂ uCA uCB

namespace PFunctor
namespace CofreeP

variable {P : PFunctor.{uA, uB}}

/-! ## Cogeneration and coiteration -/

/-- The one-layer projection from the cofree polynomial to its generator.
It exposes the root position and pulls a generator direction back to the
corresponding depth-one vertex. Niu and Spivak write it `ε_P^{(1)}`. -/
def cogenerator (P : PFunctor.{uA, uB}) : Lens (CofreeP P) P where
  toFunA := M.head
  toFunB tree direction :=
    .child direction (.root (M.children tree direction))

/- Lean 4.33 compares assigned metavariable types at implicit transparency;
the retrofunctor equations below rewrite through these constants there.
`implicit_reducible` (unlike `reducible`) leaves the `rfl` simp lemmas on
`cogenerator` and `comonoid` valid, and needs no `allowUnsafeReducibility`. -/
attribute [local implicit_reducible] cogenerator comonoid Comonoid.identity Comonoid.target
  Comonoid.compose Lens.comp M.head M.children M.mapLens M.Vertex.subtree M.Vertex.append
  M.Vertex.castEquiv M.Vertex.pullMapLens

@[simp]
theorem cogenerator_toFunA (tree : M P) : (cogenerator P).toFunA tree = M.head tree :=
  rfl

@[simp]
theorem cogenerator_toFunB (tree : M P)
    (direction : P.B ((cogenerator P).toFunA tree)) :
    (cogenerator P).toFunB tree direction =
      .child direction (.root (M.children tree direction)) :=
  rfl

/-- The cofree generator projection is natural with respect to a generating
lens, across independent source and target generator universes. -/
@[simp]
theorem cogenerator_comp_map {Q : PFunctor.{uA₂, uB₂}}
    (lens : Lens P Q) :
    cogenerator Q ∘ₗ map lens = lens ∘ₗ cogenerator P := by
  apply Lens.ext_mapObj
  intro tree
  have hhead := M.head_mapLens lens tree
  refine Obj.ext hhead (Function.hfunext (congrArg Q.B hhead) ?_)
  intro (direction : Q.B (M.head (M.mapLens lens tree))) _ hdirection
  obtain rfl := (cast_eq_iff_heq (e := congrArg Q.B hhead)).2 hdirection
  apply heq_of_eq
  change M.Vertex.pullMapLens lens tree
      (.child direction (.root (M.children (M.mapLens lens tree) direction))) =
    .child (M.pullDirection lens tree direction) (.root _)
  rw [M.Vertex.pullMapLens_child, M.Vertex.castEquiv_root, M.Vertex.pullMapLens_root]

/-! ## The outgoing category of the cofree comonoid -/

/-- The categorical identity of a cofree tree is its root vertex. -/
@[simp]
theorem comonoid_identity (tree : M P) : Comonoid.identity (comonoid P) tree = .root tree :=
  rfl

/-- The categorical target of a cofree vertex is its selected subtree. -/
@[simp]
theorem comonoid_target (tree : M P) (vertex : M.Vertex tree) :
    Comonoid.target (comonoid P) tree vertex =
      M.Vertex.subtree vertex :=
  rfl

/-- Categorical composition in the cofree comonoid is finite-vertex
concatenation, in outer-then-inner path order. -/
@[simp]
theorem comonoid_compose (tree : M P) (first : M.Vertex tree)
    (second : M.Vertex (M.Vertex.subtree first)) :
    Comonoid.compose (comonoid P) tree first second =
      M.Vertex.append first second :=
  rfl

variable (C : Comonoid.{uCA, uCB})

/-- The cofree tree generated from an object of `C` by repeatedly applying
the chosen generator lens. -/
@[implicit_reducible]
def unfoldShape (lens : Lens C.carrier P) (object : C.carrier.A) : M P :=
  M.corec
    (fun current =>
      .mk (lens.toFunA current) (fun direction =>
        Comonoid.target C current (lens.toFunB current direction)))
    object

/-- One-step unfolding of the coiterated shape. -/
theorem dest_unfoldShape (lens : Lens C.carrier P)
    (object : C.carrier.A) :
    M.dest (unfoldShape C lens object) =
      .mk (lens.toFunA object) (fun direction =>
        unfoldShape C lens
          (Comonoid.target C object
            (lens.toFunB object direction))) :=
  M.dest_corec_apply _ object

/-- The root position of a coiterated tree is the position exposed by the
generator lens. -/
theorem head_unfoldShape (lens : Lens C.carrier P) (object : C.carrier.A) :
    M.head (unfoldShape C lens object) = lens.toFunA object :=
  congrArg Sigma.fst (dest_unfoldShape C lens object)

/-- Pull a root direction of a coiterated tree back to the corresponding
outgoing arrow of `C`. -/
@[implicit_reducible]
def unfoldRootDirection (lens : Lens C.carrier P)
    (object : C.carrier.A)
    (direction : P.B (M.head (unfoldShape C lens object))) :
    C.carrier.B object :=
  lens.toFunB object
    (cast (congrArg P.B (head_unfoldShape C lens object)) direction)

/-- Selecting a child of a coiterated tree continues coiteration from the
target of the pulled-back arrow. -/
theorem children_unfoldShape (lens : Lens C.carrier P)
    (object : C.carrier.A)
    (direction : P.B (M.head (unfoldShape C lens object))) :
    M.children (unfoldShape C lens object) direction =
      unfoldShape C lens
        (Comonoid.target C object
          (unfoldRootDirection C lens object direction)) :=
  congr_heq (Obj.ext_iff.mp (dest_unfoldShape C lens object)).2 (cast_heq _ direction).symm

/-- Pull a finite vertex of a coiterated tree back to the composite outgoing
arrow of `C` represented by that path. -/
@[implicit_reducible]
def unfoldDirection (lens : Lens C.carrier P) :
    (object : C.carrier.A) →
      M.Vertex (unfoldShape C lens object) → C.carrier.B object
  | object, .root _ => Comonoid.identity C object
  | object, .child direction next =>
      let first := unfoldRootDirection C lens object direction
      let childEq := children_unfoldShape C lens object direction
      Comonoid.compose C object first
        (unfoldDirection lens
          (Comonoid.target C object first)
          (M.Vertex.castEquiv childEq next))
termination_by _ vertex => M.Vertex.depth vertex
decreasing_by
  calc
    M.Vertex.depth (M.Vertex.castEquiv childEq next) =
        M.Vertex.depth next := M.Vertex.depth_castEquiv childEq next
    _ < M.Vertex.depth (.child direction next) := Nat.lt_succ_self _

@[simp]
theorem unfoldDirection_root (lens : Lens C.carrier P)
    (object : C.carrier.A) :
    unfoldDirection C lens object (.root (unfoldShape C lens object)) =
      Comonoid.identity C object := by
  rw [unfoldDirection.eq_def]

/-- Pulling back a child vertex first selects the root arrow and then composes
it with the recursively pulled-back arrow in the selected subtree. -/
theorem unfoldDirection_child (lens : Lens C.carrier P)
    (object : C.carrier.A)
    (direction : P.B (M.head (unfoldShape C lens object)))
    (next : M.Vertex
      (M.children (unfoldShape C lens object) direction)) :
    unfoldDirection C lens object (.child direction next) =
      Comonoid.compose C object
        (unfoldRootDirection C lens object direction)
        (unfoldDirection C lens
          (Comonoid.target C object
            (unfoldRootDirection C lens object direction))
          (M.Vertex.castEquiv
            (children_unfoldShape C lens object direction) next)) := by
  rw [unfoldDirection.eq_def]

private theorem unfoldDirection_heq (lens : Lens C.carrier P)
    {object object' : C.carrier.A} (hobject : object = object')
    {vertex : M.Vertex (unfoldShape C lens object)}
    {vertex' : M.Vertex (unfoldShape C lens object')}
    (hvertex : vertex ≍ vertex') :
    unfoldDirection C lens object vertex ≍
      unfoldDirection C lens object' vertex' := by
  grind

private theorem unfoldDirection_cast_object (lens : Lens C.carrier P)
    {object object' : C.carrier.A} (hobject : object = object')
    (vertex : M.Vertex (unfoldShape C lens object)) :
    unfoldDirection C lens object'
        (M.Vertex.castEquiv
          (congrArg (unfoldShape C lens) hobject) vertex) =
      cast (congrArg C.carrier.B hobject)
        (unfoldDirection C lens object vertex) := by
  subst object'
  rfl

/-- The subtree selected by a coiterated vertex is the coiteration started at
the target of the corresponding composite arrow. -/
theorem subtree_unfoldShape (lens : Lens C.carrier P) :
    (object : C.carrier.A) →
      (vertex : M.Vertex (unfoldShape C lens object)) →
      M.Vertex.subtree vertex =
        unfoldShape C lens
          (Comonoid.target C object
            (unfoldDirection C lens object vertex))
  | object, .root _ => by simp
  | object, .child direction next => by
      let first := unfoldRootDirection C lens object direction
      let childEq := children_unfoldShape C lens object direction
      have ih := subtree_unfoldShape lens (Comonoid.target C object first)
        (M.Vertex.castEquiv childEq next)
      rw [M.Vertex.subtree_child, unfoldDirection_child, Comonoid.target_compose, ← ih,
        M.Vertex.subtree_castEquiv]
termination_by _ vertex => M.Vertex.depth vertex
decreasing_by
  exact (M.Vertex.depth_castEquiv childEq next).trans_lt (Nat.lt_succ_self _)

private theorem vertex_cast_append {tree tree' : M P} (h : tree = tree')
    (initial : M.Vertex tree)
    (suffix : M.Vertex (M.Vertex.subtree initial)) :
    M.Vertex.castEquiv h (M.Vertex.append initial suffix) =
      M.Vertex.append (M.Vertex.castEquiv h initial)
        (M.Vertex.castEquiv
          (M.Vertex.subtree_castEquiv h initial).symm suffix) := by
  subst tree'
  rfl

private theorem compose_heq (object : C.carrier.A)
    {first first' : C.carrier.B object} (hfirst : first ≍ first')
    {second : C.carrier.B (Comonoid.target C object first)}
    {second' : C.carrier.B (Comonoid.target C object first')}
    (hsecond : second ≍ second') :
    Comonoid.compose C object first second =
      Comonoid.compose C object first' second' := by
  grind

/-- Pulling back a concatenated cofree vertex composes the arrows represented
by its prefix and suffix, in outer-then-inner path order. The suffix is
transported from the selected subtree to the propositionally equal coiterated
tree at the prefix target. -/
theorem unfoldDirection_append (lens : Lens C.carrier P) :
    (object : C.carrier.A) →
      (initial : M.Vertex (unfoldShape C lens object)) →
      (suffix : M.Vertex (M.Vertex.subtree initial)) →
      unfoldDirection C lens object (M.Vertex.append initial suffix) =
        Comonoid.compose C object
          (unfoldDirection C lens object initial)
          (unfoldDirection C lens
            (Comonoid.target C object
              (unfoldDirection C lens object initial))
            (M.Vertex.castEquiv
              (subtree_unfoldShape C lens object initial) suffix))
  | object, .root _, suffix => by
      have hroot (first : C.carrier.B object) (hfirst : first = Comonoid.identity C object)
          (h : unfoldShape C lens object = unfoldShape C lens (Comonoid.target C object first)) :
          unfoldDirection C lens object suffix =
            Comonoid.compose C object first
              (unfoldDirection C lens _ (M.Vertex.castEquiv h suffix)) := by
        subst hfirst
        rw [unfoldDirection_cast_object C lens (Comonoid.target_identity C object).symm,
          Comonoid.identity_compose]
      exact hroot _ (unfoldDirection_root C lens object) _
  | object, .child direction next, suffix => by
      let first := unfoldRootDirection C lens object direction
      let childEq := children_unfoldShape C lens object direction
      let next' := M.Vertex.castEquiv childEq next
      let suffix' := M.Vertex.castEquiv (M.Vertex.subtree_castEquiv childEq next).symm suffix
      let rest := unfoldDirection C lens (Comonoid.target C object first) next'
      let finalVertex := M.Vertex.castEquiv
        (subtree_unfoldShape C lens (Comonoid.target C object first) next') suffix'
      have ih := unfoldDirection_append lens (Comonoid.target C object first) next' suffix'
      have hdirection : unfoldDirection C lens object (.child direction next) =
          Comonoid.compose C object first rest :=
        unfoldDirection_child C lens object direction next
      have htarget : Comonoid.target C (Comonoid.target C object first) rest =
          Comonoid.target C object (unfoldDirection C lens object (.child direction next)) := by
        rw [hdirection, Comonoid.target_compose]
      have hvertex : finalVertex ≍ M.Vertex.castEquiv
          (subtree_unfoldShape C lens object (.child direction next)) suffix :=
        ((M.Vertex.castEquiv_heq _ _).trans (M.Vertex.castEquiv_heq _ suffix)).trans
          (M.Vertex.castEquiv_heq _ suffix).symm
      calc
        unfoldDirection C lens object (M.Vertex.append (.child direction next) suffix) =
            Comonoid.compose C object first
              (unfoldDirection C lens (Comonoid.target C object first)
                (M.Vertex.castEquiv childEq (M.Vertex.append next suffix))) := by
          rw [M.Vertex.child_append, unfoldDirection_child]
        _ = Comonoid.compose C object first
              (Comonoid.compose C (Comonoid.target C object first) rest
                (unfoldDirection C lens _ finalVertex)) := by
          rw [vertex_cast_append childEq next suffix, ih]
        _ = Comonoid.compose C object (Comonoid.compose C object first rest)
              (cast (congrArg C.carrier.B (Comonoid.target_compose C object first rest).symm)
                (unfoldDirection C lens _ finalVertex)) :=
          (Comonoid.compose_assoc C object first rest _).symm
        _ = _ :=
          compose_heq C object (heq_of_eq hdirection.symm)
            ((cast_heq _ _).trans (unfoldDirection_heq C lens htarget hvertex))
  termination_by _ initial _ => M.Vertex.depth initial
  decreasing_by
    exact (M.Vertex.depth_castEquiv childEq next).trans_lt (Nat.lt_succ_self _)

/-- The carrier lens obtained by coiteration. -/
@[implicit_reducible]
def unfoldLens (lens : Lens C.carrier P) :
    Lens C.carrier (CofreeP P) where
  toFunA := unfoldShape C lens
  toFunB := unfoldDirection C lens

@[simp]
theorem unfoldLens_toFunA (lens : Lens C.carrier P)
    (object : C.carrier.A) :
    (unfoldLens C lens).toFunA object = unfoldShape C lens object :=
  rfl

@[simp]
theorem unfoldLens_toFunB (lens : Lens C.carrier P)
    (object : C.carrier.A)
    (vertex : M.Vertex ((unfoldLens C lens).toFunA object)) :
    (unfoldLens C lens).toFunB object vertex =
      unfoldDirection C lens object vertex :=
  rfl

/-! ## Universal extension and restriction -/

/-- Restrict a retrofunctor into the cofree comonoid to its one-layer
generator lens. -/
def restrict
    (C : Comonoid.{max uA uB, max uA uB})
    (hom : Comonoid.Hom C (comonoid P)) : Lens C.carrier P :=
  cogenerator P ∘ₗ hom.toLens

/-- Extend a generator lens uniquely along the cofree polynomial comonoid at
the level of retrofunctor data. -/
def extend
    (C : Comonoid.{max uA uB, max uA uB})
    (lens : Lens C.carrier P) : Comonoid.Hom C (comonoid P) :=
  Comonoid.Hom.ofCategoryLaws (unfoldLens C lens)
    (unfoldDirection_root C lens)
    (fun object vertex => (subtree_unfoldShape C lens object vertex).symm)
    (unfoldDirection_append C lens)

@[simp]
theorem extend_toLens
    (C : Comonoid.{max uA uB, max uA uB})
    (lens : Lens C.carrier P) :
    (extend C lens).toLens = unfoldLens C lens :=
  rfl

/-- Coiteration is split by the one-layer cogenerator. -/
@[simp]
theorem cogenerator_comp_unfoldLens (lens : Lens C.carrier P) :
    cogenerator P ∘ₗ unfoldLens C lens = lens := by
  apply Lens.ext_mapObj
  intro object
  have hhead := head_unfoldShape C lens object
  refine Obj.ext hhead (Function.hfunext (congrArg P.B hhead) ?_)
  intro (direction : P.B (M.head (unfoldShape C lens object))) _ hdirection
  obtain rfl := (cast_eq_iff_heq (e := congrArg P.B hhead)).2 hdirection
  apply heq_of_eq
  change unfoldDirection C lens object
      (.child direction (.root (M.children (unfoldShape C lens object) direction))) =
    unfoldRootDirection C lens object direction
  rw [unfoldDirection_child, M.Vertex.castEquiv_root, unfoldDirection_root,
    Comonoid.compose_identity]

/-- Restricting a cofree extension recovers its generator lens. -/
@[simp]
theorem restrict_extend
    (C : Comonoid.{max uA uB, max uA uB})
    (lens : Lens C.carrier P) :
    restrict C (extend C lens) = lens :=
  cogenerator_comp_unfoldLens C lens

private theorem hom_target_oneLayer
    (C : Comonoid.{max uA uB, max uA uB})
    (hom : Comonoid.Hom C (comonoid P))
    (object : C.carrier.A)
    (direction : P.B (M.head (hom.toLens.toFunA object))) :
    hom.toLens.toFunA
        (Comonoid.target C object
          (hom.toLens.toFunB object
            (.child direction
              (.root (M.children
                (hom.toLens.toFunA object) direction))))) =
      M.children (hom.toLens.toFunA object) direction :=
  hom.map_target object (.child direction (.root _))

/-- The object map of a retrofunctor into the cofree comonoid is the
coiteration of its restriction to one-layer generators. -/
theorem unfoldShape_restrict
    (C : Comonoid.{max uA uB, max uA uB})
    (hom : Comonoid.Hom C (comonoid P))
    (object : C.carrier.A) :
    unfoldShape C (restrict C hom) object = hom.toLens.toFunA object := by
  conv_rhs => rw [← M.corec_dest (hom.toLens.toFunA object)]
  refine M.corec_eq_corec
    (fun current =>
      ⟨(restrict C hom).toFunA current, fun direction =>
        Comonoid.target C current
          ((restrict C hom).toFunB current direction)⟩)
    M.dest
    (fun source tree => hom.toLens.toFunA source = tree)
    object (hom.toLens.toFunA object) rfl ?_
  rintro source _ rfl
  exact ⟨M.head (hom.toLens.toFunA source),
    fun direction => Comonoid.target C source ((restrict C hom).toFunB source direction),
    M.children (hom.toLens.toFunA source), rfl, rfl, hom_target_oneLayer C hom source⟩

private theorem homDirection_heq
    (C : Comonoid.{max uA uB, max uA uB})
    (hom : Comonoid.Hom C (comonoid P))
    {object object' : C.carrier.A} (hobject : object = object')
    {vertex : M.Vertex (hom.toLens.toFunA object)}
    {vertex' : M.Vertex (hom.toLens.toFunA object')}
    (hvertex : vertex ≍ vertex') :
    hom.toLens.toFunB object vertex ≍
      hom.toLens.toFunB object' vertex' := by
  grind

/-- Pulling a coiterated vertex back through the restricted generator lens
recovers the original retrofunctor's pullback of the corresponding vertex. -/
private theorem unfoldDirection_restrict
    (C : Comonoid.{max uA uB, max uA uB})
    (hom : Comonoid.Hom C (comonoid P)) :
    (object : C.carrier.A) →
      (vertex : M.Vertex (unfoldShape C (restrict C hom) object)) →
      unfoldDirection C (restrict C hom) object vertex =
        hom.toLens.toFunB object
          (M.Vertex.castEquiv
            (unfoldShape_restrict C hom object) vertex)
  | object, .root _ => by
      rw [unfoldDirection_root, M.Vertex.castEquiv_root]
      exact (hom.map_identity object).symm
  | object, .child direction next => by
      let shapeEq := unfoldShape_restrict C hom object
      let mappedDirection := M.castDirection shapeEq direction
      let mappedNext := M.Vertex.castEquiv (M.children_castDirection shapeEq direction) next
      let firstVertex : M.Vertex (hom.toLens.toFunA object) :=
        .child mappedDirection (.root (M.children (hom.toLens.toFunA object) mappedDirection))
      let first := hom.toLens.toFunB object firstVertex
      let nativeNext := M.Vertex.castEquiv
        (children_unfoldShape C (restrict C hom) object direction) next
      have ih := unfoldDirection_restrict (C := C) hom (Comonoid.target C object first) nativeNext
      have hvertices :
          M.Vertex.castEquiv (unfoldShape_restrict C hom _) nativeNext ≍
            cast (congrArg (comonoid P).carrier.B (hom.map_target object firstVertex).symm)
              mappedNext :=
        ((M.Vertex.castEquiv_heq _ _).trans (M.Vertex.castEquiv_heq _ next)).trans
          ((cast_heq _ _).trans (M.Vertex.castEquiv_heq _ next)).symm
      calc
        unfoldDirection C (restrict C hom) object (.child direction next) =
            Comonoid.compose C object first
              (unfoldDirection C (restrict C hom) (Comonoid.target C object first) nativeNext) :=
          unfoldDirection_child C (restrict C hom) object direction next
        _ = Comonoid.compose C object first
              (hom.toLens.toFunB (Comonoid.target C object first)
                (cast (congrArg (comonoid P).carrier.B
                  (hom.map_target object firstVertex).symm) mappedNext)) :=
          compose_heq C object HEq.rfl
            ((heq_of_eq ih).trans (homDirection_heq C hom rfl hvertices))
        _ = hom.toLens.toFunB object (M.Vertex.append firstVertex mappedNext) :=
          (hom.map_compose object firstVertex mappedNext).symm
        _ = hom.toLens.toFunB object
              (M.Vertex.castEquiv shapeEq (.child direction next)) :=
          congrArg (hom.toLens.toFunB object)
            (M.Vertex.castEquiv_child shapeEq direction next).symm
  termination_by _ vertex => M.Vertex.depth vertex
  decreasing_by
    exact (M.Vertex.depth_castEquiv _ next).trans_lt (Nat.lt_succ_self _)

/-- Extending the restriction of a retrofunctor into the cofree polynomial
comonoid recovers the original retrofunctor. -/
@[simp]
theorem extend_restrict
    (C : Comonoid.{max uA uB, max uA uB})
    (hom : Comonoid.Hom C (comonoid P)) :
    extend C (restrict C hom) = hom := by
  apply Comonoid.Hom.ext
  apply Lens.ext_mapObj
  intro object
  have hshape := unfoldShape_restrict C hom object
  refine Obj.ext hshape (Function.hfunext (congrArg M.Vertex hshape) ?_)
  intro vertex _ hvertex
  obtain rfl := (cast_eq_iff_heq (e := congrArg M.Vertex hshape)).2 hvertex
  exact heq_of_eq (unfoldDirection_restrict C hom object vertex)

/-- The cofree polynomial comonoid's universal property as an equivalence
between retrofunctors into it and lenses into its generator polynomial. -/
def homEquiv
    (C : Comonoid.{max uA uB, max uA uB}) :
    Comonoid.Hom C (comonoid P) ≃ Lens C.carrier P where
  toFun := restrict C
  invFun := extend C
  left_inv := extend_restrict C
  right_inv := restrict_extend C

/-- Two retrofunctors into a cofree polynomial comonoid are equal when their
one-layer cogenerator projections agree. -/
theorem hom_ext_cogenerator
    {C : Comonoid.{max uA uB, max uA uB}}
    {f g : Comonoid.Hom C (comonoid P)}
    (h : cogenerator P ∘ₗ f.toLens = cogenerator P ∘ₗ g.toLens) :
    f = g :=
  (homEquiv (P := P) C).injective h

/-- The cofree hom-set equivalence is natural in its source comonoid. -/
theorem homEquiv_naturality_left
    {C₁ C₂ : Comonoid.{max uA uB, max uA uB}}
    (pre : Comonoid.Hom C₁ C₂)
    (hom : Comonoid.Hom C₂ (comonoid P)) :
    homEquiv (P := P) C₁ (pre.comp hom) =
      homEquiv (P := P) C₂ hom ∘ₗ pre.toLens :=
  rfl

/-- The cofree hom-set equivalence is natural in its generator polynomial. -/
theorem homEquiv_naturality_right
    {Q : PFunctor.{uA, uB}}
    (C : Comonoid.{max uA uB, max uA uB})
    (lens : Lens P Q)
    (hom : Comonoid.Hom C (comonoid P)) :
    homEquiv (P := Q) C (hom.comp (mapHom lens)) =
      lens ∘ₗ homEquiv (P := P) C hom :=
  congrArg (· ∘ₗ hom.toLens) (cogenerator_comp_map lens)

end CofreeP
end PFunctor

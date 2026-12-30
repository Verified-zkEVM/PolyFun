/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.PFunctor.Cofree
public import PolyFun.PFunctor.Comonoid
public import PolyFun.PFunctor.M.Vertex

/-!
# The cofree polynomial comonoid

For a polynomial `P`, `CofreeP P` has potentially infinite `P`-trees as
positions and finite rooted vertices of each tree as directions. Labelling
every finite vertex by an element of a type `α` gives the ordinary cofree
comonad `CofreeC P α` (`PFunctor.CofreeP.objEquiv`). As a comonoid for the composition product
`◃`, `CofreeP P` is a category. Its objects are the trees, and a morphism out of a tree is a
finite vertex. The identity is the root vertex, the codomain of a vertex is the subtree rooted
there, and composition concatenates paths.

This is the direct M-type presentation of the cofree polynomial comonoid from
Niu and Spivak [NS24], Chapter 8 (Definition 8.2, Exercise 8.16, Propositions 8.18 and
8.33). Libkind and Spivak [LS25] use the cofree comonoid as the object on which free monads act.

## Main definitions

* `PFunctor.CofreeP`: the polynomial of `P`-trees and their finite rooted vertices.
* `PFunctor.CofreeP.objEquiv`: the extension `(CofreeP P).Obj α` is equivalent to
  `CofreeC P α`.
* `PFunctor.CofreeP.map`: the lens `CofreeP P ⇆ CofreeP Q` induced by a lens `P ⇆ Q`.
* `PFunctor.CofreeP.counit`, `PFunctor.CofreeP.comul`: the root vertex and the subtree
  decomposition.
* `PFunctor.CofreeP.comonoid`: the cofree comonoid as a `PFunctor.Comonoid`.
* `PFunctor.CofreeP.mapHom`: `map` as a comonoid morphism.

## Main statements

* `PFunctor.CofreeP.counit_comul`, `PFunctor.CofreeP.comul_counit`,
  `PFunctor.CofreeP.comul_assoc`: the comonoid laws.
* `PFunctor.CofreeP.map_id`, `PFunctor.CofreeP.map_comp_map`: `map` is functorial.
* `PFunctor.CofreeP.map_counit`, `PFunctor.CofreeP.map_comul`: `map` preserves the counit and the
  comultiplication.

## References

Niu and Spivak [NS24] and Libkind and Spivak [LS25]; see `REFERENCES.md`.
-/

@[expose] public section

universe uA uB uA₂ uB₂ uA₃ uB₃ v

namespace PFunctor

/-- The polynomial of potentially infinite `P`-trees and their finite rooted
vertices. -/
@[reducible]
def CofreeP (P : PFunctor.{uA, uB}) :
    PFunctor.{max uA uB, max uA uB} :=
  .mk (M P) M.Vertex

namespace CofreeP

variable {P : PFunctor.{uA, uB}} {α : Type v}

/-! ## Polynomial extension and `CofreeC` -/

/-- One coalgebra step for decorating every finite vertex of an unlabelled
M-type tree. -/
def decodeStep (x : (CofreeP P).Obj α) :
    constProd P α ((CofreeP P).Obj α) :=
  .mk ((x.snd (.root x.fst), M.head x.fst)) (fun direction =>
    .mk (M.children x.fst direction) (fun vertex =>
      x.snd (.child direction vertex)))

/-- Restrict a vertex-labelled M-type tree to one child subtree. -/
def childObj (x : (CofreeP P).Obj α)
    (direction : P.B (M.head x.fst)) : (CofreeP P).Obj α :=
  .mk (M.children x.fst direction) (fun vertex =>
    x.snd (.child direction vertex))

/-- Decorate every finite vertex of an unlabelled M-type tree, producing the
ordinary type-level cofree comonad. -/
def decode (x : (CofreeP P).Obj α) : CofreeC P α :=
  M.corec decodeStep x

/-- Forget the label component of one `constProd P α` node. -/
@[implicit_reducible]
def forgetLabels (P : PFunctor.{uA, uB}) (α : Type v) :
    Lens (constProd P α) P :=
  Prod.snd ⇆ fun _ => id

/-- Erase all labels from a type-level cofree tree. -/
@[implicit_reducible]
def erase (tree : CofreeC P α) : M P :=
  M.mapLens (forgetLabels P α) tree

/-- Recover an unlabelled shape together with the label observed at every
finite vertex. -/
def encode (tree : CofreeC P α) : (CofreeP P).Obj α :=
  .mk (erase tree) (fun vertex =>
    CofreeC.head
      (M.Vertex.subtree
        (M.Vertex.pullMapLens (forgetLabels P α) tree vertex)))

/-- One-step unfolding of `decode`. -/
theorem dest_decode (x : (CofreeP P).Obj α) :
    M.dest (decode x) =
      .mk ((x.snd (.root x.fst), M.head x.fst)) (fun direction =>
        decode (.mk (M.children x.fst direction) (fun vertex =>
          x.snd (.child direction vertex)))) :=
  M.dest_corec_apply decodeStep x

/-- Decoding and then erasing preserves the exact unlabelled M-type shape. -/
@[simp]
theorem erase_decode (x : (CofreeP P).Obj α) :
    erase (decode x) = x.fst := by
  have h : (fun state : (CofreeP P).Obj α => state.fst) =
      M.corec fun state => Lens.mapObj (forgetLabels P α) (decodeStep state) :=
    M.corec_unique _ _ fun _ => rfl
  rw [erase, decode, M.mapLens_corec, ← h]

/-- The root of `decode x` contains exactly the root label and polynomial
shape stored by `x`. -/
theorem head_decode (x : (CofreeP P).Obj α) :
    M.head (decode x) = (x.snd (.root x.fst), M.head x.fst) :=
  congrArg Obj.fst (dest_decode x)

/-- Transport a source direction to the corresponding root direction of the
decoded cofree tree. -/
def toDecodeDirection (x : (CofreeP P).Obj α)
    (direction : P.B (M.head x.fst)) :
    P.B (M.head (decode x)).2 :=
  cast (congrArg (constProd P α).B (head_decode x).symm) direction

/-- Decoding commutes with restriction to a child subtree. -/
theorem children_decode (x : (CofreeP P).Obj α)
    (direction : P.B (M.head x.fst)) :
    M.children (decode x) (toDecodeDirection x direction) =
      decode (childObj x direction) :=
  congr_heq (Obj.ext_iff.mp (dest_decode x)).2 (cast_heq _ direction)

@[simp]
theorem forgetLabels_toFunB (shape : (constProd P α).A)
    (direction : P.B shape.2) :
    (forgetLabels P α).toFunB shape direction = direction :=
  rfl

/-- Pulling back the transported direction through label erasure selects the
same decoded child direction. -/
theorem pullDirection_decode (x : (CofreeP P).Obj α)
    (direction : P.B (M.head x.fst)) :
    M.pullDirection (forgetLabels P α) (decode x)
        (M.castDirection (erase_decode x).symm direction) =
      toDecodeDirection x direction := by
  simp [M.pullDirection, M.castDirection, toDecodeDirection]

@[simp]
theorem encode_root_label (tree : CofreeC P α) :
    (encode tree).snd (.root (erase tree)) = CofreeC.head tree :=
  rfl

/-- Restricting an encoding to one erased child is exactly the encoding of
the corresponding source child. -/
theorem encode_child (tree : CofreeC P α)
    (direction : P.B (M.head (erase tree))) :
    ((.mk (M.children (erase tree) direction) (fun vertex =>
        (encode tree).snd (.child direction vertex))) :
      (CofreeP P).Obj α) =
    encode (M.children tree
      (M.pullDirection (forgetLabels P α) tree direction)) := by
  have childEq := M.children_mapLens (forgetLabels P α) tree direction
  refine Obj.ext childEq (Function.hfunext (congrArg M.Vertex childEq) ?_)
  intro leftVertex rightVertex hVertex
  obtain rfl : cast (congrArg M.Vertex childEq) leftVertex = rightVertex :=
    cast_eq_iff_heq.2 hVertex
  exact heq_of_eq (congrArg (fun vertex => CofreeC.head (M.Vertex.subtree vertex))
    (M.Vertex.pullMapLens_child (forgetLabels P α) tree direction leftVertex) :)

/-- `encode` is a coalgebra morphism from a labelled cofree tree to the
vertex-decoration coalgebra used by `decode`. -/
theorem decodeStep_encode (tree : CofreeC P α) :
    decodeStep (encode tree) =
      (constProd P α).map encode (M.dest tree) := by
  have hPosition : (decodeStep (encode tree)).fst = (M.dest tree).fst :=
    Prod.ext (encode_root_label tree) (M.head_mapLens (forgetLabels P α) tree)
  have hB := congrArg (constProd P α).B hPosition
  refine Obj.ext hPosition (Function.hfunext hB ?_)
  intro leftDirection rightDirection hDirection
  obtain rfl : M.pullDirection (forgetLabels P α) tree leftDirection = rightDirection :=
    eq_of_heq ((cast_heq hB leftDirection).trans hDirection)
  exact heq_of_eq (encode_child tree leftDirection)

private theorem encode_decode_label (x : (CofreeP P).Obj α)
    (vertex : M.Vertex x.fst) :
    (encode (decode x)).snd
        (cast (congrArg M.Vertex (erase_decode x).symm) vertex) =
      x.snd vertex := by
  cases x using Obj.rec with | mk tree labels =>
  change M.Vertex tree at vertex
  induction vertex with
  | root tree =>
      let x : (CofreeP P).Obj α := .mk tree labels
      calc
        _ = (encode (decode x)).snd (.root (erase (decode x))) :=
          congrArg (encode (decode x)).snd (M.Vertex.castEquiv_root (erase_decode x).symm)
        _ = CofreeC.head (decode x) := encode_root_label (decode x)
        _ = labels (.root tree) := congrArg Prod.fst (head_decode x)
  | child direction next ih =>
      let x : (CofreeP P).Obj α := .mk _ labels
      let erasedDirection := M.castDirection (erase_decode x).symm direction
      have hobj := encode_child (decode x) erasedDirection
      rw [pullDirection_decode, children_decode] at hobj
      calc
        _ = (encode (decode x)).snd (.child erasedDirection (M.Vertex.castEquiv
              (M.children_castDirection (erase_decode x).symm direction) next)) :=
          congrArg (encode (decode x)).snd
            (M.Vertex.castEquiv_child (erase_decode x).symm direction next)
        _ = (encode (decode (childObj x direction))).snd
              (M.Vertex.castEquiv (erase_decode (childObj x direction)).symm next) :=
          (congr_heq (Obj.ext_iff.mp hobj).2
            ((M.Vertex.castEquiv_heq _ next).trans (M.Vertex.castEquiv_heq _ next).symm) :)
        _ = labels (.child direction next) := ih fun vertex => labels (.child direction vertex)

/-- Decoding and then re-encoding preserves the exact unlabelled tree and
every finite vertex label. -/
@[simp]
theorem encode_decode (x : (CofreeP P).Obj α) :
    encode (decode x) = x := by
  refine Obj.ext (erase_decode x) (Function.hfunext (congrArg M.Vertex (erase_decode x)) ?_)
  intro leftVertex rightVertex hVertex
  obtain rfl : cast (congrArg M.Vertex (erase_decode x).symm) rightVertex = leftVertex :=
    cast_eq_iff_heq.2 hVertex.symm
  exact heq_of_eq (encode_decode_label x rightVertex)

/-- Encoding and then decoding a type-level cofree tree is the identity. -/
@[simp]
theorem decode_encode (tree : CofreeC P α) :
    decode (encode tree) = tree := by
  have h : (fun source : CofreeC P α => decode (encode source)) = M.corec M.dest :=
    M.corec_unique _ _ fun source => by rw [decode, M.dest_corec, decodeStep_encode]; rfl
  exact (congrFun h tree).trans (M.corec_dest tree)

/-- Pointwise, the extension of the cofree polynomial is represented by the
ordinary type-level cofree comonad. The file proves no naturality statement
for this equivalence. -/
def objEquiv : (CofreeP P).Obj α ≃ CofreeC P α where
  toFun := decode
  invFun := encode
  left_inv := encode_decode
  right_inv := decode_encode

/-! ## Functoriality in the generating polynomial -/

/-- Map cofree-polynomial trees covariantly along a generating lens and pull
their finite vertices back contravariantly. -/
@[implicit_reducible]
def map {Q : PFunctor.{uA₂, uB₂}} (lens : Lens P Q) :
    Lens (CofreeP P) (CofreeP Q) where
  toFunA := M.mapLens lens
  toFunB := M.Vertex.pullMapLens lens

@[simp]
theorem map_toFunA {Q : PFunctor.{uA₂, uB₂}} (lens : Lens P Q)
    (tree : (CofreeP P).A) :
    (map lens).toFunA tree = M.mapLens lens tree :=
  rfl

@[simp]
theorem map_toFunB {Q : PFunctor.{uA₂, uB₂}} (lens : Lens P Q)
    (tree : (CofreeP P).A)
    (vertex : (CofreeP Q).B ((map lens).toFunA tree)) :
    (map lens).toFunB tree vertex =
      M.Vertex.pullMapLens lens tree vertex :=
  rfl

/-- Package the child of a mapped cofree tree together with its vertex
pullback. This equality hides the dependent transport induced by
`M.children_mapLens`, so consumers can rewrite the complete child object
without separating its shape from its direction family. -/
theorem map_childObj {Q : PFunctor.{uA₂, uB₂}} (lens : Lens P Q)
    (tree : (CofreeP P).A)
    (direction : Q.B (M.head (M.mapLens lens tree))) :
    let sourceDirection := M.pullDirection lens tree direction
    let sourceChild := M.children tree sourceDirection
    let childEq := M.children_mapLens lens tree direction
    ((.mk (M.children (M.mapLens lens tree) direction) (fun vertex =>
      M.Vertex.pullMapLens lens sourceChild (M.Vertex.castEquiv childEq vertex))) :
      (CofreeP Q).Obj (M.Vertex sourceChild)) =
      .mk (M.mapLens lens sourceChild) (M.Vertex.pullMapLens lens sourceChild) := by
  dsimp only
  cases M.children_mapLens lens tree direction
  rfl

/-- Pointwise container form of identity preservation for `CofreeP.map`. -/
private theorem map_obj_id (tree : (CofreeP P).A) :
    ((.mk ((map (Lens.id P)).toFunA tree) ((map (Lens.id P)).toFunB tree)) :
      (CofreeP P).Obj (M.Vertex tree)) =
    .mk tree id := by
  have hPosition := M.mapLens_id tree
  refine Obj.ext hPosition (Function.hfunext (congrArg M.Vertex hPosition) ?_)
  intro leftVertex rightVertex hVertex
  exact heq_of_eq ((M.Vertex.pullMapLens_id tree leftVertex).trans (cast_eq_iff_heq.2 hVertex))

/-- Mapping along the identity lens is the identity. -/
@[simp]
theorem map_id : map (Lens.id P) = Lens.id (CofreeP P) :=
  Lens.ext_mapObj _ _ map_obj_id

variable {Q : PFunctor.{uA₂, uB₂}}

/-- Pointwise container form of composition preservation for `CofreeP.map`. -/
private theorem map_obj_comp {R : PFunctor.{uA₃, uB₃}}
    (g : Lens Q R) (f : Lens P Q) (tree : (CofreeP P).A) :
    ((.mk ((map g ∘ₗ map f).toFunA tree) ((map g ∘ₗ map f).toFunB tree)) :
      (CofreeP R).Obj (M.Vertex tree)) =
    .mk ((map (g ∘ₗ f)).toFunA tree) ((map (g ∘ₗ f)).toFunB tree) := by
  have hPosition := (M.mapLens_comp g f tree).symm
  refine Obj.ext hPosition (Function.hfunext (congrArg M.Vertex hPosition) ?_)
  intro leftVertex rightVertex hVertex
  obtain rfl : cast (congrArg M.Vertex hPosition.symm) rightVertex = leftVertex :=
    cast_eq_iff_heq.2 hVertex.symm
  exact heq_of_eq (M.Vertex.pullMapLens_comp g f tree rightVertex).symm

/-- Mapping preserves lens composition. This is intentionally not a simp
lemma: `Lens.mapObj_comp` owns the canonical object-level normal form. -/
theorem map_comp_map {R : PFunctor.{uA₃, uB₃}}
    (g : Lens Q R) (f : Lens P Q) :
    map g ∘ₗ map f = map (g ∘ₗ f) :=
  Lens.ext_mapObj _ _ (map_obj_comp g f)

/-! ## Substitution-comonoid structure -/

/-- The counit selects the root vertex of an infinite tree. -/
def counit : Lens (CofreeP P) y.{max uA uB, max uA uB} where
  toFunA _ := PUnit.unit
  toFunB tree _ := .root tree

/-- Comultiplication exposes every rooted subtree. A nested pair of vertices
is pulled back by path concatenation. -/
def comul : Lens (CofreeP P) (CofreeP P ◃ CofreeP P) where
  toFunA tree := ⟨tree, M.Vertex.subtree⟩
  toFunB _ vertices := M.Vertex.append vertices.1 vertices.2

@[simp]
theorem counit_toFunB (tree : (CofreeP P).A)
    (direction : y.{max uA uB, max uA uB}.B
      ((counit (P := P)).toFunA tree)) :
    (counit (P := P)).toFunB tree direction = .root tree :=
  rfl

@[simp]
theorem comul_toFunA (tree : (CofreeP P).A) :
    (comul (P := P)).toFunA tree =
      ⟨tree, M.Vertex.subtree⟩ :=
  rfl

@[simp]
theorem comul_toFunB (tree : (CofreeP P).A)
    (vertices : (CofreeP P ◃ CofreeP P).B
      ((comul (P := P)).toFunA tree)) :
    (comul (P := P)).toFunB tree vertices =
      M.Vertex.append vertices.1 vertices.2 :=
  rfl

/-- Left counit law: comultiplying and then taking the root of the outer tree is the
identity. -/
theorem counit_comul :
    Lens.Equiv.yComp.toLens ∘ₗ
        ((counit (P := P)) ◃ₗ Lens.id (CofreeP P)) ∘ₗ
      comul (P := P) =
    Lens.id (CofreeP P) :=
  rfl

/-- Right counit law: comultiplying and then taking the root of every inner subtree is the
identity. -/
theorem comul_counit :
    Lens.Equiv.compY.toLens ∘ₗ
        (Lens.id (CofreeP P) ◃ₗ counit (P := P)) ∘ₗ
      comul (P := P) =
    Lens.id (CofreeP P) :=
  Lens.ext _ _ (fun _ => rfl) fun _ => funext M.Vertex.append_root_right

/-- The left-associated composite of cofree-tree comultiplication. -/
private def comulAssocLeft :
    Lens (CofreeP P) (CofreeP P ◃ (CofreeP P ◃ CofreeP P)) :=
  Lens.Equiv.compAssoc.toLens ∘ₗ
      (comul (P := P) ◃ₗ Lens.id (CofreeP P)) ∘ₗ
    comul (P := P)

/-- The right-associated composite of cofree-tree comultiplication. -/
private def comulAssocRight :
    Lens (CofreeP P) (CofreeP P ◃ (CofreeP P ◃ CofreeP P)) :=
  (Lens.id (CofreeP P) ◃ₗ comul (P := P)) ∘ₗ comul (P := P)

/-- The left-associated two-level subtree object below a fixed first vertex. -/
private def comulAssocLeftAt {tree : M P} (first : M.Vertex tree) :
    (CofreeP P ◃ CofreeP P).Obj (M.Vertex tree) :=
  .mk ⟨M.Vertex.subtree first, fun second =>
      M.Vertex.subtree (M.Vertex.append first second)⟩ (fun direction =>
      M.Vertex.append (M.Vertex.append first direction.1) direction.2)

/-- The right-associated two-level subtree object below a fixed first vertex. -/
private def comulAssocRightAt {tree : M P} (first : M.Vertex tree) :
    (CofreeP P ◃ CofreeP P).Obj (M.Vertex tree) :=
  .mk ⟨M.Vertex.subtree first, M.Vertex.subtree⟩ (fun direction =>
      M.Vertex.append first
        (M.Vertex.append direction.1 direction.2))

/-- Associativity below a fixed first vertex. Induction on that finite vertex
turns the child case into ordinary payload relabelling. -/
private theorem comul_assoc_at {tree : M P} : (first : M.Vertex tree) →
    comulAssocLeftAt first = comulAssocRightAt first
  | .root _ => rfl
  | .child direction next =>
      congrArg ((CofreeP P ◃ CofreeP P).map (M.Vertex.child direction)) (comul_assoc_at next)

/-- Assemble a three-level object from the two-level object below each first
vertex. -/
private def comulAssocNode (tree : M P)
    (below : (first : M.Vertex tree) →
      (CofreeP P ◃ CofreeP P).Obj α) :
    (CofreeP P ◃ (CofreeP P ◃ CofreeP P)).Obj α :=
  .mk ⟨tree, fun first => (below first).fst⟩
    (fun direction => (below direction.1).snd direction.2)

/-- Pointwise container form of coassociativity. -/
private theorem comul_assoc_obj (tree : M P) :
    ((.mk ((comulAssocLeft (P := P)).toFunA tree) ((comulAssocLeft (P := P)).toFunB tree)) :
      (CofreeP P ◃ (CofreeP P ◃ CofreeP P)).Obj (M.Vertex tree)) =
    .mk ((comulAssocRight (P := P)).toFunA tree) ((comulAssocRight (P := P)).toFunB tree) :=
  congrArg (comulAssocNode tree) (funext comul_assoc_at)

/-- Cofree comultiplication is coassociative: selecting a subtree and then a
subtree inside it is the same as selecting the concatenated vertex. -/
theorem comul_assoc :
    Lens.Equiv.compAssoc.toLens ∘ₗ
          (comul (P := P) ◃ₗ Lens.id (CofreeP P)) ∘ₗ
        comul (P := P) =
      (Lens.id (CofreeP P) ◃ₗ comul (P := P)) ∘ₗ
        comul (P := P) :=
  Lens.ext_mapObj _ _ comul_assoc_obj

/-- The cofree substitution comonoid generated by `P`. -/
def comonoid (P : PFunctor.{uA, uB}) :
    Comonoid.{max uA uB, max uA uB} where
  carrier := CofreeP P
  counit := counit
  comul := comul
  counit_comul := counit_comul
  comul_counit := comul_counit
  comul_assoc := comul_assoc

@[simp]
theorem comonoid_carrier (P : PFunctor.{uA, uB}) :
    (comonoid P).carrier = CofreeP P :=
  rfl

@[simp]
theorem comonoid_counit (P : PFunctor.{uA, uB}) :
    (comonoid P).counit = counit :=
  rfl

@[simp]
theorem comonoid_comul (P : PFunctor.{uA, uB}) :
    (comonoid P).comul = comul :=
  rfl

/-! ## Functoriality of the cofree comonoid -/

private theorem cast_composite_direction {Q : PFunctor.{uA, uB}}
    (tree : M Q) {children children' : M.Vertex tree → M Q}
    (h : children = children') (vertex : M.Vertex tree)
    (next : M.Vertex (children vertex)) :
    cast (congrArg (CofreeP Q ◃ CofreeP Q).B
      (congrArg
        (fun current =>
          (⟨tree, current⟩ : (CofreeP Q ◃ CofreeP Q).A)) h))
      (⟨vertex, next⟩ : (CofreeP Q ◃ CofreeP Q).B ⟨tree, children⟩) =
    (⟨vertex, M.Vertex.castEquiv (congrFun h vertex) next⟩ :
      (CofreeP Q ◃ CofreeP Q).B ⟨tree, children'⟩) := by
  subst h
  rfl

/- Lean 4.33 compares assigned metavariable types at implicit transparency;
the naturality equations below rewrite vertices indexed through `comonoid`
comultiplication and lens composition, which must unfold there for the
rewrites to type-check. -/
attribute [local implicit_reducible] comonoid comul counit Lens.comp

/-- Mapping cofree trees along a generating lens preserves the root counit.
This theorem uses the common-generator-universe specialization chosen for
`mapHom`; the underlying `CofreeP.map` remains heterogeneous. -/
theorem map_counit {Q : PFunctor.{uA, uB}} (lens : Lens P Q) :
    (comonoid Q).counit ∘ₗ map lens = (comonoid P).counit :=
  rfl

private theorem map_comul_obj {Q : PFunctor.{uA, uB}}
    (lens : Lens P Q) (tree : M P) :
    let left := (comonoid Q).comul ∘ₗ map lens
    let right := (map lens ◃ₗ map lens) ∘ₗ (comonoid P).comul
    ((.mk (left.toFunA tree) (left.toFunB tree)) :
      (CofreeP Q ◃ CofreeP Q).Obj (M.Vertex tree)) =
    .mk (right.toFunA tree) (right.toFunB tree) := by
  dsimp only
  have hChildren : M.Vertex.subtree = fun vertex : M.Vertex (M.mapLens lens tree) =>
      M.mapLens lens (M.Vertex.subtree (M.Vertex.pullMapLens lens tree vertex)) :=
    funext fun vertex => (M.Vertex.subtree_pullMapLens lens tree vertex).symm
  have hPosition := congrArg
    (fun current => (⟨M.mapLens lens tree, current⟩ : (CofreeP Q ◃ CofreeP Q).A)) hChildren
  refine Obj.ext hPosition
    (Function.hfunext (congrArg (CofreeP Q ◃ CofreeP Q).B hPosition) ?_)
  rintro ⟨vertex, next⟩ rightDirection hDirection
  -- `rightDirection` is `⟨vertex, next⟩` with `next` transported along `hChildren`.
  obtain rfl := (cast_composite_direction (M.mapLens lens tree) hChildren vertex next).symm.trans
    (cast_eq_iff_heq.2 hDirection)
  exact heq_of_eq (M.Vertex.pullMapLens_append lens tree vertex next)

/-- Mapping cofree trees along a generating lens preserves vertex
concatenation, hence cofree comultiplication. -/
theorem map_comul {Q : PFunctor.{uA, uB}} (lens : Lens P Q) :
    (comonoid Q).comul ∘ₗ map lens =
      (map lens ◃ₗ map lens) ∘ₗ (comonoid P).comul :=
  Lens.ext_mapObj _ _ (map_comul_obj lens)

/-- The cofree-comonoid action on a generating lens, as a comonoid morphism. Unlike `map`,
which allows `P` and `Q` in different universes, `mapHom` takes `P` and `Q` in one universe
pair. Then the two carriers, in the universe `max uA uB`, agree definitionally, as
`Comonoid.Hom` requires. -/
def mapHom {Q : PFunctor.{uA, uB}} (lens : Lens P Q) :
    Comonoid.Hom (comonoid P) (comonoid Q) where
  toLens := map lens
  map_counit := map_counit lens
  map_comul := map_comul lens

@[simp]
theorem mapHom_toLens {Q : PFunctor.{uA, uB}} (lens : Lens P Q) :
    (mapHom lens).toLens = map lens :=
  rfl

/-- `mapHom` sends the identity lens to the identity comonoid morphism. -/
@[simp]
theorem mapHom_id :
    mapHom (Lens.id P) = Comonoid.Hom.id (comonoid P) :=
  Comonoid.Hom.ext _ _ map_id

/-- `mapHom` sends composition of lenses to composition of comonoid morphisms. -/
@[simp]
theorem mapHom_comp_mapHom {Q R : PFunctor.{uA, uB}}
    (f : Lens P Q) (g : Lens Q R) :
    (mapHom f).comp (mapHom g) = mapHom (g ∘ₗ f) :=
  Comonoid.Hom.ext _ _ (map_comp_map g f)

end CofreeP
end PFunctor

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.IPFunctor.Basic
public import PolyFun.PFunctor.M.Vertex

/-!
# Indexed M-types

`IPFunctor.IM P i` is the final coalgebra of an indexed polynomial endofunctor
`P : IPFunctor.Endo I`, at index `i`. An element is a possibly infinite tree that starts at
index `i`. Each node chooses a shape at its index, and each child sits at the source index that
`P.src` assigns to its direction. Clients build trees with `IPFunctor.IM.mk` and
`IPFunctor.IM.corec`, take them apart with `IPFunctor.IM.dest`, and prove equalities with
`IPFunctor.IM.bisim`.

## Main definitions

* `IPFunctor.IM`: the indexed M-type.
* `IPFunctor.IM.dest`, `IPFunctor.IM.mk`: the destructor and constructor.
* `IPFunctor.IM.destEquiv`: the destructor as an equivalence with `P.Obj (IM P) i`.
* `IPFunctor.IM.corec`: corecursion from a coalgebra `step : (i : I) → X i → P.Obj X i`.
* `IPFunctor.IM.IsBisimulation`: a relation whose related trees destruct to a common shape
  with related children.

## Main statements

* `IPFunctor.IM.dest_corec`, `IPFunctor.IM.corec_unique`: `corec` satisfies the defining
  equation of corecursion and is the unique map that does.
* `IPFunctor.IM.bisim`: trees related by a bisimulation are equal.

## Implementation notes

An `IM P i` is represented as an ordinary M-tree over `P.sigmaPFunctor` together with a proof
that every child root has the source index prescribed by `P.src`. The proof quantifies over
every finite vertex. It is proposition-valued and therefore carries no proof-relevant tree
data: all proof-relevant choices live in the underlying M-tree.
-/

@[expose] public section

universe uI uA uB uX

namespace IPFunctor

variable {I : Type uI} (P : IPFunctor.Endo.{uI, uA, uB} I)

namespace IM

/-- The root index stored in the sigma-erased representation. -/
def rootIndex (tree : PFunctor.M P.sigmaPFunctor) : I :=
  (PFunctor.M.dest tree).fst.1

/-- The source-index law at the root of one sigma-erased tree. -/
def EdgeCoherent (tree : PFunctor.M P.sigmaPFunctor) : Prop :=
  let node := PFunctor.M.dest tree
  ∀ direction : P.B node.fst.1 node.fst.2,
    rootIndex P (node.snd direction) =
      P.src node.fst.1 node.fst.2 direction

/-- Every edge of a sigma-erased M-tree carries the source index prescribed
by the indexed polynomial. -/
def WellIndexed (tree : PFunctor.M P.sigmaPFunctor) : Prop :=
  ∀ vertex : PFunctor.M.Vertex tree,
    EdgeCoherent P (PFunctor.M.Vertex.subtree vertex)

end IM

/-- The indexed M-type of `P` at root index `i`.

The representation is implementation-facing so its invariants can be audited;
ordinary clients should use `dest`, `mk`, and `corec`. -/
structure IM (i : I) where
  /-- Build the audit-facing representation from an erased tree and its
  root/all-edge coherence certificates. -/
  ofCore ::
  /-- The underlying ordinary M-tree over the sigma-bundled polynomial. -/
  toM : PFunctor.M P.sigmaPFunctor
  /-- The bundled root index is the advertised indexed-M fiber. -/
  root_eq : IM.rootIndex P toM = i
  /-- Every finite edge carries the source index prescribed by `P.src`. -/
  wellIndexed : IM.WellIndexed P toM

namespace IM

variable {P} {i : I}

/-- The indexed shape exposed at the root. -/
def head (tree : IM P i) : P.A i := by
  rw [← tree.root_eq]
  exact (PFunctor.M.dest tree.toM).fst.2

/-- The indexed child selected by one root direction. -/
def child (tree : IM P i) (direction : P.B i tree.head) :
    IM P (P.src i tree.head direction) := by
  rcases tree with ⟨tree, rootEq, wellIndexed⟩
  cases rootEq
  change P.B (PFunctor.M.dest tree).fst.1 (PFunctor.M.dest tree).fst.2 at direction
  refine {
    toM := (PFunctor.M.dest tree).snd direction
    root_eq := wellIndexed (.root tree) direction
    wellIndexed := fun vertex => wellIndexed (.child direction vertex)
  }

/-- Destructor of the indexed final coalgebra. -/
def dest (tree : IM P i) : P.Obj (IM P) i :=
  .mk tree.head tree.child

/-- Erase one indexed node by bundling its output index into the ordinary
sigma-polynomial shape and forgetting only the proof fields of its children. -/
def eraseObj (node : P.Obj (IM P) i) :
    P.sigmaPFunctor.Obj (PFunctor.M P.sigmaPFunctor) :=
  .mk ⟨i, node.fst⟩ (fun direction => (node.snd direction).toM)

/-- The sigma-erased destruction of an indexed tree is its indexed
destruction with the root index bundled into the shape. -/
theorem toM_dest (tree : IM P i) :
    PFunctor.M.dest tree.toM = eraseObj (dest tree) := by
  obtain ⟨tree, rfl, _⟩ := tree
  rfl

/-- Two indexed M-trees are equal when their sigma-erased trees are equal;
the root and edge-coherence fields are propositions. -/
@[ext]
theorem ext (left right : IM P i) (h : left.toM = right.toM) : left = right := by
  rcases left with ⟨left, leftRoot, leftWellIndexed⟩
  rcases right with ⟨right, rightRoot, rightWellIndexed⟩
  cases h
  rfl

/-- Constructor of the indexed final coalgebra. -/
def mk (node : P.Obj (IM P) i) : IM P i := by
  rcases node with ⟨shape, children⟩
  let underlying : P.sigmaPFunctor.Obj (PFunctor.M P.sigmaPFunctor) :=
    .mk ⟨i, shape⟩ (fun direction => (children direction).toM)
  let tree := PFunctor.M.mk underlying
  refine {
    toM := tree
    root_eq := rfl
    wellIndexed := ?_
  }
  intro vertex
  cases vertex with
  | root => exact fun direction => (children direction).root_eq
  | child direction next => exact (children direction).wellIndexed next

@[simp]
theorem head_mk (node : P.Obj (IM P) i) : (mk node).head = node.fst := rfl

@[simp]
theorem dest_mk (node : P.Obj (IM P) i) : dest (mk node) = node := rfl

@[simp]
theorem mk_dest (tree : IM P i) : mk (dest tree) = tree := by
  obtain ⟨tree, rfl, _⟩ := tree
  exact ext _ _ (PFunctor.M.mk_dest tree)

/-- Constructor/destructor equivalence for the indexed final coalgebra. -/
def destEquiv : IM P i ≃ P.Obj (IM P) i where
  toFun := dest
  invFun := mk
  left_inv := mk_dest
  right_inv := dest_mk

/-- Equality of indexed M-trees follows from equality of their one-step
destructions. -/
theorem eq_of_dest_eq {left right : IM P i}
    (h : dest left = dest right) : left = right :=
  destEquiv.injective h

@[simp]
theorem dest_inj {left right : IM P i} :
    dest left = dest right ↔ left = right :=
  ⟨eq_of_dest_eq, fun h => h ▸ rfl⟩

section Corec

variable {X : I → Type uX}

/-- Sigma-totalized coalgebra step used by the representation of indexed
corecursion as ordinary M-type corecursion. -/
def totalStep (step : (i : I) → X i → P.Obj X i) :
    (Σ i, X i) → P.sigmaPFunctor.Obj (Σ i, X i)
  | ⟨i, state⟩ =>
      let node := step i state
      (.mk ⟨i, node.fst⟩ (fun direction =>
        ⟨P.src i node.fst direction, node.snd direction⟩))

theorem corecTree_vertex
    (step : (i : I) → X i → P.Obj X i) (seed : Σ i, X i) :
    ∀ {tree : PFunctor.M P.sigmaPFunctor},
      tree = PFunctor.M.corec (totalStep (P := P) step) seed →
      (vertex : PFunctor.M.Vertex tree) →
      EdgeCoherent P (PFunctor.M.Vertex.subtree vertex) := by
  intro tree hTree vertex
  induction vertex generalizing seed with
  | root =>
      subst hTree
      exact fun _ => rfl
  | child direction next ih =>
      subst hTree
      exact ih ((totalStep step seed).snd direction) rfl

theorem corecTree_wellIndexed
    (step : (i : I) → X i → P.Obj X i) (seed : Σ i, X i) :
    WellIndexed P (PFunctor.M.corec (totalStep (P := P) step) seed) :=
  corecTree_vertex (P := P) step seed rfl

/-- Corecursor into the indexed final coalgebra. -/
def corec (step : (i : I) → X i → P.Obj X i) (i : I) (state : X i) :
    IM P i := by
  let tree := PFunctor.M.corec (totalStep (P := P) step) ⟨i, state⟩
  exact {
    toM := tree
    root_eq := rfl
    wellIndexed := corecTree_wellIndexed (P := P) step ⟨i, state⟩
  }

@[simp]
theorem toM_corec (step : (i : I) → X i → P.Obj X i)
    (i : I) (state : X i) :
    (corec (P := P) step i state).toM =
      PFunctor.M.corec (totalStep (P := P) step) ⟨i, state⟩ :=
  rfl

/-- The defining equation of indexed corecursion. -/
@[simp]
theorem dest_corec (step : (i : I) → X i → P.Obj X i)
    (i : I) (state : X i) :
    dest (corec (P := P) step i state) =
      P.map (fun j next => corec (P := P) step j next) (step i state) :=
  rfl

/-- Indexed corecursion is the unique fiberwise map commuting with the
coalgebra destructors. -/
theorem corec_unique (step : (i : I) → X i → P.Obj X i)
    (f : (i : I) → X i → IM P i)
    (commute : ∀ i state,
      dest (f i state) = P.map (fun j next => f j next) (step i state)) :
    f = fun i state => corec (P := P) step i state := by
  have hTotal : (fun seed : Σ i, X i => (f seed.1 seed.2).toM) =
      PFunctor.M.corec (totalStep (P := P) step) :=
    PFunctor.M.corec_unique _ _ fun ⟨i, state⟩ => by rw [toM_dest, commute]; rfl
  exact funext₂ fun i state => ext _ _ (congrFun hTotal ⟨i, state⟩)

/-- Corecursing from the indexed destructor is the identity. -/
@[simp]
theorem corec_dest (tree : IM P i) :
    corec (P := P) (fun _ next => dest next) i tree = tree :=
  (congrFun₂ (corec_unique (fun _ => dest) (fun _ => id) fun _ _ => rfl) i tree).symm

end Corec

/-! ## Bisimulation -/

/-- A cast-free bisimulation on indexed M-types.  Related trees destruct to a
common indexed shape, and corresponding children are related in the source
fiber selected by that shape and direction. -/
def IsBisimulation
    (R : (i : I) → IM P i → IM P i → Prop) : Prop :=
  ∀ i left right, R i left right →
    ∃ shape,
      ∃ leftChildren rightChildren :
        (direction : P.B i shape) → IM P (P.src i shape direction),
      dest left = .mk shape leftChildren ∧
      dest right = .mk shape rightChildren ∧
      ∀ direction, R (P.src i shape direction)
        (leftChildren direction) (rightChildren direction)

/-- Indexed bisimulation implies equality.  The proof lifts the relation to
the sigma-erased ordinary M-trees and applies `PFunctor.M.bisim`; clients never
need to cross the representation boundary. -/
theorem bisim
    (R : (i : I) → IM P i → IM P i → Prop)
    (hR : IsBisimulation (P := P) R)
    {i : I} {left right : IM P i} (h : R i left right) :
    left = right := by
  apply ext
  let lifted : PFunctor.M P.sigmaPFunctor →
      PFunctor.M P.sigmaPFunctor → Prop :=
    fun erasedLeft erasedRight =>
      ∃ i, ∃ left right : IM P i,
        R i left right ∧ erasedLeft = left.toM ∧ erasedRight = right.toM
  apply PFunctor.M.bisim lifted
  · rintro _ _ ⟨index, left, right, hRelated, rfl, rfl⟩
    obtain ⟨shape, leftChildren, rightChildren, hLeft, hRight, hChildren⟩ :=
      hR index left right hRelated
    exact ⟨⟨index, shape⟩, fun direction => (leftChildren direction).toM,
      fun direction => (rightChildren direction).toM,
      (toM_dest left).trans (congrArg eraseObj hLeft),
      (toM_dest right).trans (congrArg eraseObj hRight),
      fun direction => ⟨_, _, _, hChildren direction, rfl, rfl⟩⟩
  · exact ⟨i, left, right, h, rfl, rfl⟩

end IM

end IPFunctor

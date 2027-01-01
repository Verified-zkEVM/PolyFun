/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.PFunctor.M
public import PolyFun.PFunctor.Lens.Basic
import PolyFun.Logic.HEq

/-!
# Finite vertices of polynomial M-types

`M.Vertex t` is a finite rooted path that selects a vertex of the possibly infinite polynomial
tree `t : M P`. The root is a vertex, and a child direction followed by a vertex of that child
subtree is a vertex of the original tree. The cofree polynomial `PFunctor.CofreeP` has `M.Vertex`
as its direction type. The comultiplication of its comonoid `PFunctor.CofreeP.comonoid` sends a
tree to all of its rooted subtrees, and its backward map concatenates vertices.

## Main definitions

* `PFunctor.M.mapLens`: map a tree along a lens `P ⇆ Q`.
* `PFunctor.M.Vertex`: finite rooted vertices of a tree.
* `PFunctor.M.Vertex.subtree`, `PFunctor.M.Vertex.depth`: the subtree rooted at a vertex and
  the number of edges from the root.
* `PFunctor.M.Vertex.append`: concatenate a vertex with a vertex of its subtree.
* `PFunctor.M.Vertex.splitAt`: split a vertex at a given depth.
* `PFunctor.M.Vertex.IsPrefix`: one vertex is a prefix of another.
* `PFunctor.M.Vertex.castEquiv`: transport vertices along an equality of trees.
* `PFunctor.M.Vertex.pullMapLens`: pull a vertex of `M.mapLens l t` back to a vertex of `t`.

## Main statements

* `PFunctor.M.mapLens_id`, `PFunctor.M.mapLens_comp`: `M.mapLens` respects identities and
  composition.
* `PFunctor.M.Vertex.append_assoc`, `PFunctor.M.Vertex.depth_append`: concatenation is
  associative up to transport and adds depths.
* `PFunctor.M.Vertex.append_splitAt`: splitting a vertex and concatenating the parts gives it
  back.
* `PFunctor.M.Vertex.pullMapLens_id`, `PFunctor.M.Vertex.pullMapLens_comp`: pulling vertices
  back respects identities and composition up to transport.

## Implementation notes

`M.Vertex` is the coinductive counterpart of `PFunctor.FreeM.Cursor`: both are finite prefixes
that select a residual tree. Here `append`, `depth` and `subtree` correspond to the cursor
operations `comp`, `length` and `residual`. `Vertex` is indexed only by the source tree, and
`subtree` computes the selected subtree. This makes vertices the direction type of the cofree
polynomial directly, at the cost of explicit transports when composing paths.
-/

@[expose] public section

universe uA uB uA₂ uB₂ uA₃ uB₃ v

namespace PFunctor
namespace M

variable {P : PFunctor.{uA, uB}}

/-! ## Mapping M-types along lenses -/

variable {Q : PFunctor.{uA₂, uB₂}}

/-- Map a potentially infinite polynomial tree along a lens. Target
directions are pulled back through the lens to select the corresponding source
child. -/
def mapLens (l : Lens P Q) (tree : M P) : M Q :=
  M.corec (fun source => l.mapObj (M.dest source)) tree

/-- One-step unfolding of `mapLens`. -/
theorem dest_mapLens (l : Lens P Q) (tree : M P) :
    M.dest (mapLens l tree) =
      .mk (l.toFunA (M.head tree)) (fun direction =>
        mapLens l (M.children tree
          (l.toFunB (M.head tree) direction))) :=
  M.dest_corec_apply _ tree

/-- The root position of a mapped M-type tree. -/
theorem head_mapLens (l : Lens P Q) (tree : M P) :
    M.head (mapLens l tree) = l.toFunA (M.head tree) :=
  congrArg PFunctor.Obj.fst (dest_mapLens l tree)

/-- Pull a root direction of a mapped tree back to the source root. -/
def pullDirection (l : Lens P Q) (tree : M P)
    (direction : Q.B (M.head (mapLens l tree))) : P.B (M.head tree) :=
  l.toFunB (M.head tree)
    (cast (congrArg Q.B (head_mapLens l tree)) direction)

/-- Selecting a child after mapping agrees with mapping the source child
selected by the pulled-back direction. -/
theorem children_mapLens (l : Lens P Q) (tree : M P)
    (direction : Q.B (M.head (mapLens l tree))) :
    M.children (mapLens l tree) direction =
      mapLens l (M.children tree (pullDirection l tree direction)) :=
  congr_heq (Obj.ext_iff.mp (dest_mapLens l tree)).2 (cast_heq _ direction).symm

/-- Mapping a tree along the identity lens does not change it. -/
@[simp]
theorem mapLens_id (tree : M P) : mapLens (Lens.id P) tree = tree :=
  M.corec_dest tree

/-- Mapping M-type trees respects composition of polynomial lenses. -/
theorem mapLens_comp {R : PFunctor.{uA₃, uB₃}} (g : Lens Q R)
    (f : Lens P Q) (tree : M P) :
    mapLens (g ∘ₗ f) tree = mapLens g (mapLens f tree) := by
  refine (congrFun (M.corec_unique _ (fun source => mapLens g (mapLens f source))
    fun source => ?_) tree).symm
  rw [mapLens, M.dest_corec, mapLens, M.dest_corec]
  rfl

/-- Mapping commutes with M-type corecursion by mapping each coalgebra step. -/
theorem mapLens_corec {α : Type v} (l : Lens P Q) (step : α → P α)
    (seed : α) :
    mapLens l (M.corec step seed) =
      M.corec (fun state => Lens.mapObj l (step state)) seed := by
  refine congrFun (M.corec_unique _ (fun state => mapLens l (M.corec step state))
    fun state => ?_) seed
  rw [mapLens, M.dest_corec, M.dest_corec]
  rfl

/-! ## Dependent transport along tree equalities -/

/-- Transport a root direction along an equality of its ambient M-type
trees. -/
def castDirection {tree tree' : M P} (h : tree = tree')
    (direction : P.B (M.head tree)) : P.B (M.head tree') :=
  cast (congrArg (fun current => P.B (M.head current)) h) direction

/-- Selecting a transported direction in an equal M-type tree recovers the
same child subtree. -/
theorem children_castDirection {tree tree' : M P} (h : tree = tree')
    (direction : P.B (M.head tree)) :
    M.children tree direction =
      M.children tree' (castDirection h direction) := by
  subst h
  rfl

/-- Pulling a root direction through a composite lens is the same as pulling
it through the two lenses successively. -/
theorem pullDirection_comp {R : PFunctor.{uA₃, uB₃}}
    (g : Lens Q R) (f : Lens P Q) (tree : M P)
    (direction : R.B (M.head (M.mapLens (g ∘ₗ f) tree))) :
    M.pullDirection (g ∘ₗ f) tree direction =
      M.pullDirection f tree
        (M.pullDirection g (M.mapLens f tree)
          (M.castDirection (M.mapLens_comp g f tree) direction)) := by
  refine congrArg (f.toFunB (M.head tree)) (eq_of_heq ?_)
  refine .trans (PolyFun.Logic.dependent_apply_heq g.toFunB (M.head_mapLens f tree).symm ?_)
    (cast_heq _ _).symm
  exact (cast_heq _ direction).trans ((cast_heq _ _).trans (cast_heq _ direction)).symm

/-- A finite rooted vertex of an M-type tree. -/
inductive Vertex : (t : M P) → Type (max uA uB) where
  /-- The root vertex. -/
  | root (t : M P) : Vertex t
  /-- Descend through one direction and continue in the selected child. -/
  | child {t : M P} (direction : P.B (M.head t))
      (next : Vertex (M.children t direction)) : Vertex t

namespace Vertex

/-- Transport finite vertices along an equality of their ambient trees. -/
def castEquiv {t t' : M P} (h : t = t') : Vertex t ≃ Vertex t' :=
  _root_.Equiv.cast (congrArg Vertex h)

/-- Successive vertex transports compose to transport along the composite tree
equality. -/
@[simp]
theorem castEquiv_trans {t t' t'' : M P} (h : t = t') (h' : t' = t'')
    (vertex : Vertex t) :
    castEquiv h' (castEquiv h vertex) = castEquiv (h.trans h') vertex := by
  subst t' t''
  rfl

/-- Transporting a vertex forward and then back is the identity. -/
@[simp 1100]
theorem castEquiv_symm_castEquiv {t t' : M P} (h : t = t')
    (vertex : Vertex t) :
    castEquiv h.symm (castEquiv h vertex) = vertex := by
  subst t'
  rfl

/-- Transporting a vertex along a tree equality is heterogeneously equal to the
original vertex. -/
theorem castEquiv_heq {t t' : M P} (h : t = t') (vertex : Vertex t) :
    castEquiv h vertex ≍ vertex :=
  cast_heq (congrArg Vertex h) vertex

/-- The rooted subtree selected by a finite vertex. -/
def subtree : {t : M P} → Vertex t → M P
  | _, .root t => t
  | _, .child _ next => subtree next

@[simp]
theorem subtree_root (t : M P) : subtree (.root t) = t :=
  rfl

@[simp]
theorem subtree_child {t : M P} (direction : P.B (M.head t))
    (next : Vertex (M.children t direction)) :
    subtree (.child direction next) = subtree next :=
  rfl

/-- The number of child edges from the root to a vertex. -/
def depth : {t : M P} → Vertex t → Nat
  | _, .root _ => 0
  | _, .child _ next => depth next + 1

@[simp]
theorem depth_root (t : M P) : depth (.root t) = 0 :=
  rfl

@[simp]
theorem depth_child {t : M P} (direction : P.B (M.head t))
    (next : Vertex (M.children t direction)) :
    depth (.child direction next) = depth next + 1 :=
  rfl

/-- Concatenate a vertex from `t` with a vertex in the selected rooted
subtree. -/
def append : {t : M P} → (initial : Vertex t) →
    Vertex (subtree initial) → Vertex t
  | _, .root _, suffix => suffix
  | _, .child direction next, suffix =>
      .child direction (append next suffix)

@[simp]
theorem root_append (t : M P) (suffix : Vertex t) :
    append (.root t) suffix = suffix :=
  rfl

@[simp]
theorem child_append {t : M P} (direction : P.B (M.head t))
    (next : Vertex (M.children t direction))
    (suffix : Vertex (subtree next)) :
    append (.child direction next) suffix =
      .child direction (append next suffix) :=
  rfl

@[simp]
theorem append_root_right {t : M P} (vertex : Vertex t) :
    append vertex (.root (subtree vertex)) = vertex := by
  induction vertex with
  | root => rfl
  | child direction next ih =>
      exact congrArg (Vertex.child direction) ih

@[simp]
theorem subtree_append {t : M P} (initial : Vertex t)
    (suffix : Vertex (subtree initial)) :
    subtree (append initial suffix) = subtree suffix := by
  match initial with
  | .root _ => rfl
  | .child _ next => exact subtree_append next suffix

/- Lean 4.33 compares assigned metavariable types at implicit transparency;
the `append` equations below rewrite vertices indexed by `subtree`, which
must unfold there for the rewrites to type-check. -/
attribute [local implicit_reducible] subtree

/-- The depth of a concatenation is the sum of the depths. -/
@[simp]
theorem depth_append {t : M P} (initial : Vertex t)
    (suffix : Vertex (subtree initial)) :
    depth (append initial suffix) = depth initial + depth suffix := by
  induction initial with
  | root => exact (Nat.zero_add _).symm
  | child direction next ih =>
      rw [child_append, depth_child, depth_child, ih, Nat.add_right_comm]

/-- Concatenation of vertices is associative, up to transport along
`subtree_append`. -/
theorem append_assoc {t : M P} (first : Vertex t)
    (second : Vertex (subtree first))
    (third : Vertex (subtree second)) :
    append (append first second)
        (castEquiv (subtree_append first second).symm third) =
      append first (append second third) := by
  induction first with
  | root => rfl
  | child direction next ih =>
      exact congrArg (Vertex.child direction) (ih second third)

/-- Canonically split a vertex after at most `n` edges.  The first component
is a prefix vertex of the original tree and the second is the residual vertex
inside its selected subtree. -/
def splitAt : (n : Nat) → {t : M P} → (vertex : Vertex t) →
    Σ initial : Vertex t, Vertex (subtree initial)
  | 0, t, vertex => ⟨.root t, vertex⟩
  | _ + 1, t, .root _ => ⟨.root t, .root t⟩
  | n + 1, _, .child direction next =>
      let split := splitAt n next
      ⟨.child direction split.1, split.2⟩

@[simp]
theorem splitAt_zero {t : M P} (vertex : Vertex t) :
    splitAt 0 vertex = ⟨.root t, vertex⟩ :=
  rfl

@[simp]
theorem splitAt_succ_root (n : Nat) (t : M P) :
    splitAt (n + 1) (.root t) = ⟨.root t, .root t⟩ :=
  rfl

@[simp]
theorem splitAt_succ_child (n : Nat) {t : M P}
    (direction : P.B (M.head t))
    (next : Vertex (M.children t direction)) :
    splitAt (n + 1) (.child direction next) =
      ⟨.child direction (splitAt n next).1, (splitAt n next).2⟩ :=
  rfl

/-- Recombining the canonical split recovers the original vertex. -/
@[simp]
theorem append_splitAt (n : Nat) {t : M P} (vertex : Vertex t) :
    append (splitAt n vertex).1 (splitAt n vertex).2 = vertex := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
      cases vertex with
      | root => rfl
      | child direction next =>
          exact congrArg (Vertex.child direction) (ih next)

/-- The depth of the canonical prefix is `min n depth`. -/
theorem depth_splitAt_fst (n : Nat) {t : M P} (vertex : Vertex t) :
    depth (splitAt n vertex).1 = min n (depth vertex) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
      cases vertex with
      | root => simp
      | child direction next => simp_all

/-- The residual depth is the original depth minus the split depth. -/
theorem depth_splitAt_snd (n : Nat) {t : M P} (vertex : Vertex t) :
    depth (splitAt n vertex).2 = depth vertex - n := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
      cases vertex with
      | root => simp
      | child direction next => simp_all

/-- Splitting at the full depth yields the vertex itself followed by the root
of its selected subtree. -/
theorem splitAt_depth {t : M P} (vertex : Vertex t) :
    splitAt (depth vertex) vertex =
      ⟨vertex, .root (subtree vertex)⟩ := by
  induction vertex with
  | root => rfl
  | child direction next ih =>
      rw [depth_child, splitAt_succ_child, ih]
      rfl

/-- Descend one additional edge from an already selected vertex. -/
def descend {t : M P} (vertex : Vertex t) (direction : P.B (M.head (subtree vertex))) : Vertex t :=
  append vertex (.child direction (.root (M.children (subtree vertex) direction)))

@[simp]
theorem subtree_descend {t : M P} (vertex : Vertex t) (direction : P.B (M.head (subtree vertex))) :
    subtree (descend vertex direction) = M.children (subtree vertex) direction := by
  simp [descend]

@[simp]
theorem depth_descend {t : M P} (vertex : Vertex t) (direction : P.B (M.head (subtree vertex))) :
    depth (descend vertex direction) = depth vertex + 1 := by
  simp [descend]

/-- The position label exposed at a selected vertex. -/
def positionAt {t : M P} (vertex : Vertex t) : P.A :=
  M.head (subtree vertex)

@[simp]
theorem positionAt_root (t : M P) : positionAt (.root t) = M.head t :=
  rfl

@[simp]
theorem positionAt_child {t : M P} (direction : P.B (M.head t))
    (next : Vertex (M.children t direction)) :
    positionAt (.child direction next) = positionAt next :=
  rfl

/-- `IsPrefix initial vertex` means that `vertex` is obtained by appending a residual
vertex to `initial`. -/
def IsPrefix {t : M P} (initial vertex : Vertex t) : Prop :=
  ∃ suffix : Vertex (subtree initial), append initial suffix = vertex

@[simp]
theorem root_isPrefix {t : M P} (vertex : Vertex t) :
    IsPrefix (.root t) vertex :=
  ⟨vertex, rfl⟩

@[refl]
theorem isPrefix_refl {t : M P} (vertex : Vertex t) :
    IsPrefix vertex vertex :=
  ⟨.root (subtree vertex), append_root_right vertex⟩

@[trans]
theorem IsPrefix.trans {t : M P} {first second third : Vertex t}
    (hFirst : IsPrefix first second) (hSecond : IsPrefix second third) :
    IsPrefix first third := by
  obtain ⟨middle, rfl⟩ := hFirst
  obtain ⟨last, rfl⟩ := hSecond
  refine ⟨append middle (castEquiv (subtree_append first middle) last), ?_⟩
  rw [← append_assoc, castEquiv_symm_castEquiv]

/-- The prefix returned by `splitAt` is a prefix of the original vertex. -/
theorem splitAt_fst_isPrefix (n : Nat) {t : M P} (vertex : Vertex t) :
    IsPrefix (splitAt n vertex).1 vertex :=
  ⟨(splitAt n vertex).2, append_splitAt n vertex⟩

@[simp]
theorem castEquiv_root {t t' : M P} (h : t = t') :
    castEquiv h (.root t) = .root t' := by
  subst h
  rfl

@[simp]
theorem castEquiv_child {t t' : M P} (h : t = t')
    (direction : P.B (M.head t))
    (next : Vertex (M.children t direction)) :
    castEquiv h (.child direction next) =
      .child (M.castDirection h direction)
        (castEquiv (M.children_castDirection h direction) next) := by
  subst h
  rfl

@[simp]
theorem castEquiv_rfl {t : M P} (vertex : Vertex t) :
    castEquiv rfl vertex = vertex :=
  rfl

@[simp]
theorem depth_castEquiv {t t' : M P} (h : t = t') (vertex : Vertex t) :
    depth (castEquiv h vertex) = depth vertex := by
  subst h
  rfl

@[simp]
theorem subtree_castEquiv {t t' : M P} (h : t = t') (vertex : Vertex t) :
    subtree (castEquiv h vertex) = subtree vertex := by
  subst h
  rfl

/-- Structural implementation of vertex pullback.  The equality records that
the current target subtree is the image of the current source subtree, so the
recursive call can follow the vertex constructor directly. -/
def pullMapLensAux (l : Lens P Q) (tree : M P) :
    (target : M Q) → target = M.mapLens l tree → Vertex target → Vertex tree
  | _, _, .root _ => .root tree
  | target, htarget, .child direction next =>
      let mappedDirection := M.castDirection htarget direction
      let sourceDirection := M.pullDirection l tree mappedDirection
      let childEq := (M.children_castDirection htarget direction).trans
        (M.children_mapLens l tree mappedDirection)
      .child sourceDirection
        (pullMapLensAux l (M.children tree sourceDirection)
          (M.children target direction) childEq next)

/-- Pull a finite vertex of a mapped M-type tree back through the generating
lens. -/
def pullMapLens (l : Lens P Q) (tree : M P)
    (vertex : Vertex (M.mapLens l tree)) : Vertex tree :=
  pullMapLensAux l tree (M.mapLens l tree) rfl vertex

private theorem pullMapLensAux_eq_pullMapLens (l : Lens P Q) (tree : M P)
    (target : M Q) (htarget : target = M.mapLens l tree)
    (vertex : Vertex target) :
    pullMapLensAux l tree target htarget vertex =
      pullMapLens l tree (castEquiv htarget vertex) := by
  subst target
  rfl

@[simp]
theorem pullMapLens_root (l : Lens P Q) (tree : M P) :
    pullMapLens l tree (.root (M.mapLens l tree)) = .root tree :=
  rfl

/-- Constructor equation for pulling a non-root vertex through a lens. -/
@[simp]
theorem pullMapLens_child (l : Lens P Q) (tree : M P)
    (direction : Q.B (M.head (M.mapLens l tree)))
    (next : Vertex (M.children (M.mapLens l tree) direction)) :
    pullMapLens l tree (.child direction next) =
      .child (M.pullDirection l tree direction)
        (pullMapLens l
          (M.children tree (M.pullDirection l tree direction))
          (castEquiv (M.children_mapLens l tree direction) next)) :=
  congrArg (Vertex.child _) (pullMapLensAux_eq_pullMapLens l _ _ _ next)

private theorem depth_pullMapLensAux (l : Lens P Q) (tree : M P)
    (target : M Q) (htarget : target = M.mapLens l tree)
    (vertex : Vertex target) :
    depth (pullMapLensAux l tree target htarget vertex) = depth vertex := by
  induction vertex generalizing tree with
  | root => rfl
  | child direction next ih => exact congrArg (· + 1) (ih _ _)

/-- Pulling a vertex through a lens preserves its finite depth. -/
@[simp]
theorem depth_pullMapLens (l : Lens P Q) (tree : M P)
    (vertex : Vertex (M.mapLens l tree)) :
    depth (pullMapLens l tree vertex) = depth vertex :=
  depth_pullMapLensAux l tree (M.mapLens l tree) rfl vertex

private theorem subtree_pullMapLensAux (l : Lens P Q) (tree : M P)
    (target : M Q) (htarget : target = M.mapLens l tree)
    (vertex : Vertex target) :
    M.mapLens l (subtree (pullMapLensAux l tree target htarget vertex)) =
      subtree vertex := by
  induction vertex generalizing tree with
  | root => exact htarget.symm
  | child direction next ih => exact ih _ _

/-- Pulling a mapped vertex selects exactly the source subtree whose image is
the target subtree. -/
@[simp]
theorem subtree_pullMapLens (l : Lens P Q) (tree : M P)
    (vertex : Vertex (M.mapLens l tree)) :
    M.mapLens l (subtree (pullMapLens l tree vertex)) = subtree vertex :=
  subtree_pullMapLensAux l tree (M.mapLens l tree) rfl vertex

private theorem pullMapLensAux_append (l : Lens P Q) (tree : M P)
    (target : M Q) (htarget : target = M.mapLens l tree)
    (initial : Vertex target) (suffix : Vertex (subtree initial)) :
    pullMapLensAux l tree target htarget (append initial suffix) =
      append (pullMapLensAux l tree target htarget initial)
        (pullMapLensAux l
          (subtree (pullMapLensAux l tree target htarget initial))
          (subtree initial)
          (subtree_pullMapLensAux l tree target htarget initial).symm suffix) := by
  induction initial generalizing tree with
  | root => rfl
  | child direction next ih => exact congrArg (Vertex.child _) (ih _ _ _)

/-- Pulling a mapped finite path commutes with concatenation. The explicit
transport puts the target suffix in the mapped copy of the selected source
subtree. -/
theorem pullMapLens_append (l : Lens P Q) (tree : M P)
    (initial : Vertex (M.mapLens l tree))
    (suffix : Vertex (subtree initial)) :
    pullMapLens l tree (append initial suffix) =
      append (pullMapLens l tree initial)
        (pullMapLens l (subtree (pullMapLens l tree initial))
          (castEquiv (subtree_pullMapLens l tree initial).symm suffix)) :=
  (pullMapLensAux_append l tree _ rfl initial suffix).trans
    (congrArg (append _) (pullMapLensAux_eq_pullMapLens l _ _ _ suffix))

/-- Pulling finite vertices through the identity lens is the dependent
identity transport induced by `M.mapLens_id`. -/
private theorem pullMapLensAux_id (tree : M P) (target : M P)
    (htarget : target = M.mapLens (Lens.id P) tree)
    (vertex : Vertex target) :
    pullMapLensAux (Lens.id P) tree target htarget vertex =
      castEquiv (htarget.trans (M.mapLens_id tree)) vertex := by
  induction vertex generalizing tree with
  | root target => exact (castEquiv_root _).symm
  | child direction next ih =>
      rw [pullMapLensAux, castEquiv_child, Vertex.child.injEq]
      exact ⟨by simp [M.pullDirection, M.castDirection], (heq_of_eq (ih _ _)).trans
        ((castEquiv_heq _ next).trans (castEquiv_heq _ next).symm)⟩

/-- Pulling a vertex back through the identity lens is transport along `M.mapLens_id`. -/
@[simp]
theorem pullMapLens_id (tree : M P)
    (vertex : Vertex (M.mapLens (Lens.id P) tree)) :
    pullMapLens (Lens.id P) tree vertex =
      castEquiv (M.mapLens_id tree) vertex :=
  pullMapLensAux_id tree (M.mapLens (Lens.id P) tree) rfl vertex

/-- Pulling a finite vertex through a composite lens agrees with pulling it
through the two lenses successively. -/
private theorem pullMapLensAux_comp {R : PFunctor.{uA₃, uB₃}}
    (g : Lens Q R) (f : Lens P Q) (tree : M P) (target : M R)
    (htarget : target = M.mapLens (g ∘ₗ f) tree)
    (vertex : Vertex target) :
    pullMapLensAux (g ∘ₗ f) tree target htarget vertex =
      pullMapLens f tree
        (pullMapLens g (M.mapLens f tree)
          (castEquiv
            (htarget.trans (M.mapLens_comp g f tree)) vertex)) := by
  induction vertex generalizing tree with
  | root target => rw [pullMapLensAux, castEquiv_root, pullMapLens_root, pullMapLens_root]
  | child direction next ih =>
      -- Pulling a vertex back through `g` commutes with transport of the source tree.
      have hcast {source source' : M Q} (h : source = source')
          (vertex : Vertex (M.mapLens g source)) :
          castEquiv h (pullMapLens g source vertex) =
            pullMapLens g source' (castEquiv (congrArg (M.mapLens g) h) vertex) := by
        subst h
        rfl
      have hdirection : M.pullDirection (g ∘ₗ f) tree (M.castDirection htarget direction) =
          M.pullDirection f tree (M.pullDirection g (M.mapLens f tree)
            (M.castDirection (htarget.trans (M.mapLens_comp g f tree)) direction)) :=
        (M.pullDirection_comp g f tree _).trans
          (congrArg (fun d => M.pullDirection f tree (M.pullDirection g _ d))
            (cast_cast _ _ direction))
      rw [pullMapLensAux, castEquiv_child, pullMapLens_child, pullMapLens_child, hcast,
        castEquiv_trans, castEquiv_trans, Vertex.child.injEq]
      exact ⟨hdirection, (heq_of_eq (ih _ _)).trans <| PolyFun.Logic.dependent_apply_heq
        (fun d (v : Vertex (M.mapLens g (M.mapLens f (M.children tree d)))) =>
          pullMapLens f _ (pullMapLens g _ v)) hdirection
        ((castEquiv_heq _ next).trans (castEquiv_heq _ next).symm)⟩

/-- Pulling a vertex back through `g ∘ₗ f` equals pulling it back through `g` and then
through `f`, up to transport along `M.mapLens_comp`. -/
theorem pullMapLens_comp {R : PFunctor.{uA₃, uB₃}}
    (g : Lens Q R) (f : Lens P Q) (tree : M P)
    (vertex : Vertex (M.mapLens (g ∘ₗ f) tree)) :
    pullMapLens (g ∘ₗ f) tree vertex =
      pullMapLens f tree
        (pullMapLens g (M.mapLens f tree)
          (castEquiv (M.mapLens_comp g f tree) vertex)) :=
  pullMapLensAux_comp g f tree (M.mapLens (g ∘ₗ f) tree) rfl vertex

end Vertex
end M
end PFunctor

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bas Spitters
-/
module

public import PolyFun.IPFunctor.Basic

/-!
# Nested inductive types as indexed W-types

A nested inductive type has constructors whose fields apply a container to the type being
defined, as in `inductive Rose | node : List Rose → Rose`. This file presents such a type as the
W-type of a composite polynomial and proves that it is equivalent to the W-type of an indexed
polynomial over the sorts `Option J`: the sort `none` is the block, and the sort `some j` is the
auxiliary sort of container `j`. This is the mutual translation that Lean's kernel performs on
nested inductives.

* `ContainerFamily J` is a family of containers indexed by `J`, each given as the initial algebra
  of a polynomial with element positions `E` and recursive positions `F`; a recursive position
  may lead to another container of the family (`next`). `ContainerFamily.Tree R α j` is
  container `j` applied to `α`. The shapes of a container may carry data.
* `ContainerFamily.toPFunctor R j` is container `j` as a polynomial functor: its shapes are the
  trees with unit elements and its positions are the element positions of a tree.
  `ContainerFamily.treeEquiv` is the equivalence `R.Tree α j ≃ (R.toPFunctor j).Obj α`.
* `NestSig J` is a nested signature: block shapes `A` (constructor and data), direct recursive
  positions `D a`, which may be infinite, and nested positions `N a`, each under container
  `nest a k`.
* `NestSig.T S` is the nested inductive type. `NestSig.compPFunctor S` is the composite of the
  block polynomial with the containers, and `NestSig.equivW` is `S.T ≃ S.compPFunctor.W`.
* `NestSig.mutualPoly S : IPFunctor.Endo (Option J)` is the indexed polynomial of the mutual
  translation, and `IPFunctor.W` is the indexed W-type. `NestSig.toW`/`NestSig.ofW` and the four
  inverse laws give `NestSig.equivMutual : S.T ≃ S.mutualPoly.W none` and
  `NestSig.equivMutualAux : S.R.Tree S.T j ≃ S.mutualPoly.W (some j)`; `NestSig.compEquivMutual` is
  `S.compPFunctor.W ≃ S.mutualPoly.W none`.
* `NestSig.rec_toW` and `NestSig.rec_toWAux` state that the recursor `NestSig.T.rec` of the
  nested type is the recursor `IPFunctor.W.rec` of the indexed W-type along the equivalence.
* `IPFunctor.W.IsGood mk` states that an algebra of an indexed polynomial has an injective
  constructor map and the induction principle; `IPFunctor.W.equivOfGood` identifies a good
  algebra with the indexed W-type along the fold, and `IPFunctor.W.rec_corr`/`rec_unique`
  identify the functions with the ι-equations of the recursor. `NestSig.equivOfGood` and
  `NestSig.equivOfGoodAux` identify a good algebra of the mutual translation with the nested
  type and its containers. `NestSig.rec_fold_toW`/`rec_fold_toWAux`: along the fold and `toW`,
  a function with the ι-equations of an algebra is the recursor `T.rec` of the nested type with
  the algebra's minor premises (`NestSig.recAlg`).
* `ContainerFamily.comp R₁ R₂ j₂` places the elements of the containers of `R₁` into
  container `j₂` of `R₂`. `ContainerFamily.compTreeEquiv` is
  `(R₁.comp R₂ j₂).Tree α (.inl j) ≃ R₁.Tree (R₂.Tree α j₂) j`, so iterated nesting
  (`List (Option T)`) is a nested signature over `J₁ ⊕ J₂`, and the theorems above give its
  translation into a mutual block over `Option (J₁ ⊕ J₂)`.

## References

Containers and the construction of strictly positive types as W-types of containers follow
Abbott, Altenkirch and Ghani [AAG05]; indexed containers and their initial algebras follow
Altenkirch, Ghani, Hancock, McBride and Morris [AGHMM15]; see `REFERENCES.md`.
-/

set_option inductive.autoPromoteIndices false

@[expose] public section

universe u v v' uJ uI uA uB w

namespace IPFunctor

/-! ## The indexed W-type -/

/-- The W-type of an indexed polynomial endofunctor: well-founded trees whose node at sort `i`
has a shape `a : P.A i` and a child of sort `P.src i a b` for each direction `b`. -/
inductive W {I : Type uI} (P : IPFunctor.Endo.{uI, uA, uB} I) : I → Type (max uI uA uB) where
  /-- A node with its shape and children. -/
  | mk {i : I} (a : P.A i) (f : (b : P.B i a) → W P (P.src i a b)) : W P i

end IPFunctor

/-! ## Container families -/

/-- A family of containers indexed by `J`. Container `j` has shapes `A j`; a shape `c` has
element positions `E j c` and recursive positions `F j c`, the recursive position `b` leading to
container `next j c b`. -/
structure ContainerFamily (J : Type uJ) where
  /-- Shapes of container `j`. -/
  A : J → Type u
  /-- Element positions of a shape. -/
  E : (j : J) → A j → Type u
  /-- Recursive positions of a shape. -/
  F : (j : J) → A j → Type u
  /-- The container a recursive position leads to. -/
  next : (j : J) → (c : A j) → F j c → J

namespace ContainerFamily

variable {J : Type uJ} (R : ContainerFamily J)

/-- Container `j` of the family applied to `α`: the initial algebra of the polynomial of the
family, with elements in `α`. -/
inductive Tree (R : ContainerFamily.{u} J) (α : Type v) : J → Type (max uJ u v) where
  /-- A node with its shape, its elements and its recursive children. -/
  | mk (j : J) (c : R.A j) (e : R.E j c → α) (f : (b : R.F j c) → Tree R α (R.next j c b)) :
      Tree R α j

variable {R}

/-- The functorial action of a container on maps. -/
def Tree.map {α : Type v} {β : Type v'} (g : α → β) : {j : J} → R.Tree α j → R.Tree β j
  | _, .mk j c e f => .mk j c (fun x => g (e x)) (fun b => Tree.map g (f b))

/-- The shape of a tree: the tree with its elements erased. -/
def Tree.shape {α : Type v} {j : J} (t : R.Tree α j) : R.Tree PUnit.{u + 1} j :=
  t.map fun _ => PUnit.unit

/-- The element positions of a shape tree. -/
def Pos : {j : J} → R.Tree PUnit.{u + 1} j → Type u
  | _, .mk j c _ f => R.E j c ⊕ Σ b : R.F j c, Pos (f b)

/-- The elements of a tree, indexed by the positions of its shape. -/
def Tree.contents {α : Type v} : {j : J} → (t : R.Tree α j) → Pos t.shape → α
  | _, .mk j c e f => fun p =>
    match (p : R.E j c ⊕ Σ b : R.F j c, Pos (f b).shape) with
    | Sum.inl x => e x
    | Sum.inr ⟨b, p⟩ => Tree.contents (f b) p
termination_by structural _ t => t

@[simp] theorem Tree.contents_mk_inl {α : Type v} (j : J) (c : R.A j) (e : R.E j c → α)
    (f : (b : R.F j c) → R.Tree α (R.next j c b)) (x : R.E j c) :
    (Tree.mk j c e f).contents (Sum.inl x) = e x := by
  rw [Tree.contents.eq_1]

@[simp] theorem Tree.contents_mk_inr {α : Type v} (j : J) (c : R.A j) (e : R.E j c → α)
    (f : (b : R.F j c) → R.Tree α (R.next j c b)) (b : R.F j c) (p : Pos (f b).shape) :
    (Tree.mk j c e f).contents (Sum.inr ⟨b, p⟩) = (f b).contents p := by
  rw [Tree.contents.eq_1]

/-- Fill a shape tree with elements. -/
def Tree.fill {α : Type v} : {j : J} → (s : R.Tree PUnit.{u + 1} j) → (Pos s → α) → R.Tree α j
  | _, .mk j c _ f, g =>
    .mk j c (fun x => g (.inl x)) fun b => Tree.fill (f b) fun p => g (.inr ⟨b, p⟩)

theorem Tree.fill_contents_map {α : Type v} {β : Type v'} (g : α → β) : {j : J} → (t : R.Tree α j) →
    Tree.fill t.shape (fun p => g (t.contents p)) = t.map g
  | _, .mk j c e f => by
    simp only [Tree.shape, Tree.map, Tree.fill]
    congr 1
    · funext x; exact congrArg g (Tree.contents_mk_inl j c e f x)
    · funext b
      exact (congrArg (Tree.fill (f b).shape)
        (funext fun p => congrArg g (Tree.contents_mk_inr j c e f b p))).trans
        (Tree.fill_contents_map g (f b))

theorem Tree.map_id' {α : Type v} : {j : J} → (t : R.Tree α j) → t.map (fun x => x) = t
  | _, .mk j c e f => by
    simp only [Tree.map]
    congr 1
    funext b
    exact Tree.map_id' (f b)

theorem Tree.fill_contents {α : Type v} {j : J} (t : R.Tree α j) :
    Tree.fill t.shape t.contents = t :=
  (Tree.fill_contents_map (fun x => x) t).trans (Tree.map_id' t)

theorem Tree.map_fill {α : Type v} {β : Type v'} (g : α → β) :
    {j : J} → (s : R.Tree PUnit.{u + 1} j) → (h : Pos s → α) →
      (Tree.fill s h).map g = Tree.fill s (fun p => g (h p))
  | _, .mk j c e f, h => by
    simp only [Tree.map, Tree.fill]
    congr 1
    funext b
    exact Tree.map_fill g (f b) _

/-- A node of the extension: a shape with its elements, from the elements at the element
positions and the shapes with elements of the children. -/
def nodeObj {α : Type v} (j : J) (c : R.A j) (e : R.E j c → α)
    (ch : (b : R.F j c) → Σ s : R.Tree PUnit.{u + 1} (R.next j c b), Pos s → α) :
    Σ s : R.Tree PUnit.{u + 1} j, Pos s → α :=
  ⟨.mk j c (fun _ => PUnit.unit) (fun b => (ch b).1), fun
    | Sum.inl x => e x
    | Sum.inr ⟨b, p⟩ => (ch b).2 p⟩

theorem Tree.shape_contents_fill {α : Type v} : {j : J} → (s : R.Tree PUnit.{u + 1} j) →
    (g : Pos s → α) →
    (⟨(Tree.fill s g).shape, (Tree.fill s g).contents⟩ : Σ s : R.Tree PUnit.{u + 1} j, Pos s → α) =
      ⟨s, g⟩
  | _, .mk j c e f, g => by
    have h₁ : (⟨(Tree.fill (.mk j c e f) g).shape, (Tree.fill (.mk j c e f) g).contents⟩ :
        Σ s : R.Tree PUnit.{u + 1} j, Pos s → α) =
        nodeObj j c (fun x => g (Sum.inl x))
          (fun b => ⟨(Tree.fill (f b) fun p => g (Sum.inr ⟨b, p⟩)).shape,
            (Tree.fill (f b) fun p => g (Sum.inr ⟨b, p⟩)).contents⟩) := by
      simp only [nodeObj, Tree.shape, Tree.map, Tree.fill]
      congr 1
      funext p
      rcases p with x | ⟨b, p⟩
      · exact Tree.contents_mk_inl ..
      · exact Tree.contents_mk_inr ..
    have h₂ : (⟨.mk j c e f, g⟩ : Σ s : R.Tree PUnit.{u + 1} j, Pos s → α) =
        nodeObj j c (fun x => g (Sum.inl x)) (fun b => ⟨f b, fun p => g (Sum.inr ⟨b, p⟩)⟩) := by
      have he : e = fun _ => PUnit.unit := funext fun _ => rfl
      subst he
      simp only [nodeObj]
      congr 1
      funext p
      rcases p with x | ⟨b, p⟩ <;> rfl
    rw [h₁, h₂]
    congr 1
    funext b
    exact Tree.shape_contents_fill (f b) _

theorem Tree.shape_contents_of_eq_fill {α : Type v} {j : J} (t : R.Tree α j)
    (s : R.Tree PUnit.{u + 1} j) (g : Pos s → α) (h : t = Tree.fill s g) :
    (⟨t.shape, t.contents⟩ : Σ s : R.Tree PUnit.{u + 1} j, Pos s → α) = ⟨s, g⟩ := by
  subst h; exact Tree.shape_contents_fill s g

/-- Container `j` as a polynomial functor: shapes are the trees with unit elements, positions
are their element positions. -/
def toPFunctor (R : ContainerFamily.{u} J) (j : J) : PFunctor.{max uJ u, u} where
  A := R.Tree PUnit.{u + 1} j
  B := Pos

/-- A container applied to `α` is the extension of its polynomial functor ([AAG05]). -/
def treeEquiv (α : Type v) (j : J) : R.Tree α j ≃ (R.toPFunctor j).Obj α where
  toFun t := ⟨t.shape, t.contents⟩
  invFun x := Tree.fill x.1 x.2
  left_inv t := Tree.fill_contents t
  right_inv x := by
    obtain ⟨s, g⟩ := x
    exact Tree.shape_contents_fill s g

/-! ## Iterated nesting -/

section Comp

variable {J₁ J₂ : Type uJ}

/-- Iterated nesting: the containers of `R₁` with their elements placed in container `j₂` of
`R₂`. An element position of `R₁` becomes a recursive position leading to `Sum.inr j₂`. -/
def comp (R₁ : ContainerFamily.{u} J₁) (R₂ : ContainerFamily.{u} J₂) (j₂ : J₂) :
    ContainerFamily.{u} (J₁ ⊕ J₂) where
  A
    | Sum.inl j => R₁.A j
    | Sum.inr j => R₂.A j
  E
    | Sum.inl _, _ => PEmpty.{u + 1}
    | Sum.inr j, c => R₂.E j c
  F
    | Sum.inl j, c => R₁.E j c ⊕ R₁.F j c
    | Sum.inr j, c => R₂.F j c
  next
    | Sum.inl _, _, Sum.inl _ => Sum.inr j₂
    | Sum.inl j, c, Sum.inr b => Sum.inl (R₁.next j c b)
    | Sum.inr j, c, b => Sum.inr (R₂.next j c b)

variable {R₁ : ContainerFamily J₁} {R₂ : ContainerFamily J₂} {j₂ : J₂} {α : Type v}

/-- The types the containers of `R₁.comp R₂ j₂` stand for. -/
def CompTgt (R₁ : ContainerFamily.{u} J₁) (R₂ : ContainerFamily.{u} J₂) (j₂ : J₂)
    (α : Type v) : J₁ ⊕ J₂ → Type (max uJ u v)
  | Sum.inl j => R₁.Tree (R₂.Tree α j₂) j
  | Sum.inr j => R₂.Tree α j

/-- From the composite family to the iterated containers. -/
def ofComp : {s : J₁ ⊕ J₂} → (R₁.comp R₂ j₂).Tree α s → CompTgt R₁ R₂ j₂ α s
  | _, .mk (Sum.inl j) c _ f =>
    (Tree.mk j c (fun x => ofComp (f (Sum.inl x))) fun b => ofComp (f (Sum.inr b)) :
      R₁.Tree (R₂.Tree α j₂) j)
  | _, .mk (Sum.inr j) c e f => (Tree.mk j c e fun b => ofComp (f b) : R₂.Tree α j)

/-- Container `j` of `R₂` into the composite family. -/
def toCompR : {j : J₂} → R₂.Tree α j → (R₁.comp R₂ j₂).Tree α (Sum.inr j)
  | _, .mk j c e f => .mk (Sum.inr j) c e fun b => toCompR (f b)

/-- Container `j` of `R₁`, with elements in container `j₂` of `R₂`, into the composite family. -/
def toCompL : {j : J₁} → R₁.Tree (R₂.Tree α j₂) j → (R₁.comp R₂ j₂).Tree α (Sum.inl j)
  | _, .mk j c e f => .mk (Sum.inl j) c (fun x => PEmpty.elim x) fun
    | Sum.inl x => toCompR (e x)
    | Sum.inr b => toCompL (f b)

/-- The maps of the iterated containers into the composite family. -/
def toComp : (s : J₁ ⊕ J₂) → CompTgt R₁ R₂ j₂ α s → (R₁.comp R₂ j₂).Tree α s
  | Sum.inl _, t => toCompL t
  | Sum.inr _, t => toCompR t

theorem ofComp_toCompR : ∀ {j : J₂} (t : R₂.Tree α j), ofComp (toCompR (R₁ := R₁) (j₂ := j₂) t) = t
  | _, .mk j c e f => by
    rw [toCompR]
    exact congrArg (Tree.mk j c e) (funext fun b => ofComp_toCompR (f b))

theorem ofComp_toCompL : ∀ {j : J₁} (t : R₁.Tree (R₂.Tree α j₂) j), ofComp (toCompL t) = t
  | _, .mk j c e f => by
    rw [toCompL]
    exact congrArg₂ (Tree.mk j c) (funext fun x => ofComp_toCompR (e x))
      (funext fun b => ofComp_toCompL (f b))

theorem toCompR_mk (j : J₂) (c : R₂.A j) (e : R₂.E j c → α)
    (f : (b : R₂.F j c) → R₂.Tree α (R₂.next j c b)) :
    toCompR (R₁ := R₁) (j₂ := j₂) (Tree.mk j c e f) =
      .mk (Sum.inr j) c e fun b => toCompR (f b) := by
  rw [toCompR]

theorem toCompL_mk (j : J₁) (c : R₁.A j) (e : R₁.E j c → R₂.Tree α j₂)
    (f : (b : R₁.F j c) → R₁.Tree (R₂.Tree α j₂) (R₁.next j c b)) :
    toCompL (Tree.mk j c e f) = .mk (Sum.inl j) c (fun x => PEmpty.elim x) fun
      | Sum.inl x => toCompR (e x)
      | Sum.inr b => toCompL (f b) := by
  rw [toCompL]

theorem toComp_ofComp {s : J₁ ⊕ J₂} (t : (R₁.comp R₂ j₂).Tree α s) : toComp s (ofComp t) = t := by
  induction t with
  | mk s c e f ih =>
    rcases s with j | j
    · change toCompL (Tree.mk j c _ _) = _
      refine (toCompL_mk j c _ _).trans ?_
      congr 1
      · funext x; exact x.elim
      · funext b
        rcases b with x | b
        · exact ih (Sum.inl x)
        · exact ih (Sum.inr b)
    · change toCompR (Tree.mk j c _ _) = _
      refine (toCompR_mk j c _ _).trans ?_
      congr 1
      funext b
      exact ih b

/-- Iterated nesting: container `j` of `R₁` applied to container `j₂` of `R₂` applied to `α`
is container `Sum.inl j` of the composite family applied to `α`. -/
def compTreeEquiv (R₁ : ContainerFamily J₁) (R₂ : ContainerFamily J₂) (j₂ : J₂) (α : Type v)
    (j : J₁) : (R₁.comp R₂ j₂).Tree α (Sum.inl j) ≃ R₁.Tree (R₂.Tree α j₂) j where
  toFun := ofComp
  invFun := toCompL
  left_inv t := toComp_ofComp t
  right_inv := ofComp_toCompL

/-- The containers of `R₂` are containers of the composite family. -/
def compTreeEquivRight (R₁ : ContainerFamily J₁) (R₂ : ContainerFamily J₂) (j₂ : J₂)
    (α : Type v) (j : J₂) : (R₁.comp R₂ j₂).Tree α (Sum.inr j) ≃ R₂.Tree α j where
  toFun := ofComp
  invFun := toCompR
  left_inv t := toComp_ofComp t
  right_inv := ofComp_toCompR

end Comp

end ContainerFamily

/-! ## Nested signatures and the mutual translation -/

/-- A nested signature over the container family `R`: block shapes `A` (a constructor with its
data), direct recursive positions `D a`, and nested positions `N a`, the position `k` holding
container `nest a k` applied to the block. -/
structure NestSig (J : Type uJ) where
  /-- The containers. -/
  R : ContainerFamily.{u} J
  /-- Block shapes. -/
  A : Type u
  /-- Direct recursive positions. -/
  D : A → Type u
  /-- Nested positions. -/
  N : A → Type u
  /-- The container at a nested position. -/
  nest : (a : A) → N a → J

namespace NestSig

variable {J : Type uJ}

/-- The nested inductive type of a nested signature. -/
inductive T (S : NestSig.{u} J) : Type (max uJ u) where
  /-- A block node with its shape, direct recursive fields and nested fields. -/
  | node (a : S.A) (rs : S.D a → T S) (ns : (k : S.N a) → S.R.Tree (T S) (S.nest a k)) : T S

/-- The indexed polynomial of the mutual translation, over the sorts `none` (the block) and
`some j` (the auxiliary sort of container `j`). -/
def mutualPoly (S : NestSig.{u} J) : IPFunctor.Endo.{uJ, u, u} (Option J) where
  A
    | none => S.A
    | some j => S.R.A j
  B
    | none, a => S.D a ⊕ S.N a
    | some j, c => S.R.E j c ⊕ S.R.F j c
  src
    | none, _, Sum.inl _ => none
    | none, a, Sum.inr k => some (S.nest a k)
    | some _, _, Sum.inl _ => none
    | some j, c, Sum.inr b => some (S.R.next j c b)

variable {S : NestSig J}

mutual
/-- The nested type into the block sort of the mutual translation. -/
def toW : S.T → S.mutualPoly.W none
  | .node a rs ns => .mk (i := none) a fun
    | Sum.inl d => toW (rs d)
    | Sum.inr k => toWAux (ns k)
/-- A container applied to the nested type into its auxiliary sort. -/
def toWAux : {j : J} → S.R.Tree S.T j → S.mutualPoly.W (some j)
  | _, .mk j c e f => .mk (i := some j) c fun
    | Sum.inl x => toW (e x)
    | Sum.inr b => toWAux (f b)
end

theorem toW_node (a : S.A) (rs : S.D a → S.T) (ns : (k : S.N a) → S.R.Tree S.T (S.nest a k)) :
    toW (.node a rs ns) = .mk (i := none) a fun
      | Sum.inl d => toW (rs d)
      | Sum.inr k => toWAux (ns k) := by
  rw [toW]

theorem toWAux_mk (j : J) (c : S.R.A j) (e : S.R.E j c → S.T)
    (f : (b : S.R.F j c) → S.R.Tree S.T (S.R.next j c b)) :
    toWAux (.mk j c e f) = .mk (i := some j) c fun
      | Sum.inl x => toW (e x)
      | Sum.inr b => toWAux (f b) := by
  rw [toWAux]

/-- The types the sorts of the mutual translation stand for. -/
def Tgt (S : NestSig J) : Option J → Type (max uJ u)
  | none => S.T
  | some j => S.R.Tree S.T j

/-- The mutual translation back into the nested type. -/
def ofW : {s : Option J} → S.mutualPoly.W s → S.Tgt s
  | none, .mk a f => (T.node a (fun d => ofW (f (Sum.inl d))) fun k => ofW (f (Sum.inr k)) : S.T)
  | some j, .mk c f =>
    (ContainerFamily.Tree.mk j c (fun x => ofW (f (Sum.inl x))) fun b => ofW (f (Sum.inr b)) :
      S.R.Tree S.T j)

/-- The maps of the nested type into the sorts. -/
def toTgt : (s : Option J) → S.Tgt s → S.mutualPoly.W s
  | none, t => toW t
  | some _, t => toWAux t

mutual
theorem ofW_toW : ∀ t : S.T, ofW (toW t) = t
  | .node a rs ns => by
    rw [toW]
    exact congrArg₂ (T.node a) (funext fun d => ofW_toW (rs d)) (funext fun k => ofW_toWAux (ns k))
theorem ofW_toWAux : ∀ {j : J} (t : S.R.Tree S.T j), ofW (toWAux t) = t
  | _, .mk j c e f => by
    rw [toWAux]
    exact congrArg₂ (ContainerFamily.Tree.mk j c) (funext fun x => ofW_toW (e x))
      (funext fun b => ofW_toWAux (f b))
end

theorem toTgt_ofW {s : Option J} (w : S.mutualPoly.W s) : toTgt s (ofW w) = w := by
  induction w with
  | @mk i a f ih =>
    rcases i with _ | j
    · change toW (T.node a _ _) = _
      refine (toW_node (S := S) a _ _).trans (congrArg (IPFunctor.W.mk (i := none) a) ?_)
      funext b
      rcases b with d | k
      · exact ih (Sum.inl d)
      · exact ih (Sum.inr k)
    · change toWAux (ContainerFamily.Tree.mk j a _ _) = _
      refine (toWAux_mk (S := S) j a _ _).trans (congrArg (IPFunctor.W.mk (i := some j) a) ?_)
      funext b
      rcases b with x | b
      · exact ih (Sum.inl x)
      · exact ih (Sum.inr b)

theorem toW_ofW (w : S.mutualPoly.W none) : toW (ofW w) = w := toTgt_ofW w

theorem toWAux_ofW {j : J} (w : S.mutualPoly.W (some j)) : toWAux (ofW w) = w := toTgt_ofW w

/-- The nested type is the block sort of the W-type of the mutual translation. -/
def equivMutual (S : NestSig J) : S.T ≃ S.mutualPoly.W none where
  toFun := toW
  invFun := ofW
  left_inv := ofW_toW
  right_inv := toW_ofW

/-- Container `j` applied to the nested type is the auxiliary sort `some j`. -/
def equivMutualAux (S : NestSig J) (j : J) : S.R.Tree S.T j ≃ S.mutualPoly.W (some j) where
  toFun := toWAux
  invFun := ofW
  left_inv := ofW_toWAux
  right_inv := toWAux_ofW

/-! ## The recursors correspond -/

/-- Dependent function extensionality up to `HEq`. -/
theorem hfunext {α : Sort uA} {β β' : α → Sort w} {f : ∀ a, β a} {g : ∀ a, β' a}
    (h : ∀ a, HEq (f a) (g a)) : HEq f g := by
  have hβ : β = β' := funext fun a => type_eq_of_heq (h a)
  subst hβ
  exact heq_of_eq (funext fun a => eq_of_heq (h a))

section RecIso

variable {M1 : S.T → Sort w} {M2 : (j : J) → S.R.Tree S.T j → Sort w}
  (fnode : ∀ (a : S.A) (rs : S.D a → S.T) (ns : (k : S.N a) → S.R.Tree S.T (S.nest a k)),
    (∀ d, M1 (rs d)) → (∀ k, M2 (S.nest a k) (ns k)) → M1 (.node a rs ns))
  (fmk : ∀ (j : J) (c : S.R.A j) (e : S.R.E j c → S.T)
    (f : (b : S.R.F j c) → S.R.Tree S.T (S.R.next j c b)),
    (∀ x, M1 (e x)) → (∀ b, M2 (S.R.next j c b) (f b)) → M2 j (.mk j c e f))

/-- The motives of the nested recursor on the sorts of the mutual translation. -/
def Mot (M1 : S.T → Sort w) (M2 : (j : J) → S.R.Tree S.T j → Sort w) :
    (s : Option J) → S.Tgt s → Sort w
  | none, t => M1 t
  | some j, t => M2 j t

/-- The recursor of the indexed W-type, with the motives and minor premises of the nested
recursor transported along `ofW`. -/
noncomputable def recW : {s : Option J} → (w : S.mutualPoly.W s) → Mot M1 M2 s (ofW w) :=
  @IPFunctor.W.rec _ _ (fun s w => Mot M1 M2 s (ofW w)) fun {i} a f ih =>
    match i, a, f, ih with
    | none, a, f, ih =>
      fnode a (fun d => ofW (f (Sum.inl d))) (fun k => ofW (f (Sum.inr k)))
        (fun d => ih (Sum.inl d)) fun k => ih (Sum.inr k)
    | some j, c, f, ih =>
      fmk j c (fun x => ofW (f (Sum.inl x))) (fun b => ofW (f (Sum.inr b)))
        (fun x => ih (Sum.inl x)) fun b => ih (Sum.inr b)

omit fmk in
theorem heq_fnode {a : S.A} {rs rs' : S.D a → S.T}
    {ns ns' : (k : S.N a) → S.R.Tree S.T (S.nest a k)} (hr : rs = rs') (hn : ns = ns')
    {x : ∀ d, M1 (rs d)} {x' : ∀ d, M1 (rs' d)} {y : ∀ k, M2 (S.nest a k) (ns k)}
    {y' : ∀ k, M2 (S.nest a k) (ns' k)} (hx : HEq x x') (hy : HEq y y') :
    HEq (fnode a rs ns x y) (fnode a rs' ns' x' y') := by
  subst hr; subst hn; cases hx; cases hy; rfl

omit fnode in
theorem heq_fmk {j : J} {c : S.R.A j} {e e' : S.R.E j c → S.T}
    {f f' : (b : S.R.F j c) → S.R.Tree S.T (S.R.next j c b)} (he : e = e') (hf : f = f')
    {x : ∀ a, M1 (e a)} {x' : ∀ a, M1 (e' a)} {y : ∀ b, M2 (S.R.next j c b) (f b)}
    {y' : ∀ b, M2 (S.R.next j c b) (f' b)} (hx : HEq x x') (hy : HEq y y') :
    HEq (fmk j c e f x y) (fmk j c e' f' x' y') := by
  subst he; subst hf; cases hx; cases hy; rfl

mutual
/-- The recursor of the nested type is the recursor of the indexed W-type of the mutual
translation, at the block sort. -/
theorem rec_toW : ∀ t : S.T,
    HEq (T.rec (motive_1 := M1) (motive_2 := M2) fnode fmk t)
      (recW fnode fmk (toW t) : Mot M1 M2 none (ofW (toW t)))
  | .node a rs ns => by
    rw [toW_node]
    exact heq_fnode fnode (funext fun d => (ofW_toW (rs d)).symm)
      (funext fun k => (ofW_toWAux (ns k)).symm)
      (hfunext fun d => rec_toW (rs d)) (hfunext fun k => rec_toWAux (ns k))
/-- The recursor of the nested type at a container is the recursor of the indexed W-type at the
auxiliary sort. -/
theorem rec_toWAux : ∀ {j : J} (t : S.R.Tree S.T j),
    HEq (T.rec_1 (motive_1 := M1) (motive_2 := M2) fnode fmk t)
      (recW fnode fmk (toWAux t) : Mot M1 M2 (some j) (ofW (toWAux t)))
  | _, .mk j c e f => by
    rw [toWAux_mk]
    exact heq_fmk fmk (funext fun x => (ofW_toW (e x)).symm)
      (funext fun b => (ofW_toWAux (f b)).symm)
      (hfunext fun x => rec_toW (e x)) (hfunext fun b => rec_toWAux (f b))
end

end RecIso

/-! ## The composite polynomial -/

/-- The composite of the block polynomial with the containers: a shape is a block shape with a
container shape at each nested position, and a direction is a direct recursive position or an
element position of one of these container shapes. Its W-type is the nested type
(`NestSig.equivW`). -/
def compPFunctor (S : NestSig.{u} J) : PFunctor.{max uJ u, u} where
  A := Σ a : S.A, (k : S.N a) → (S.R.toPFunctor (S.nest a k)).A
  B x := S.D x.1 ⊕ Σ k : S.N x.1, (S.R.toPFunctor (S.nest x.1 k)).B (x.2 k)

/-- A node of the W-type of the composite from its block shape, its direct children and, at
each nested position, a container shape with its elements. -/
def compNode (a : S.A) (rsW : S.D a → S.compPFunctor.W)
    (ch : (k : S.N a) → (S.R.toPFunctor (S.nest a k)).Obj S.compPFunctor.W) :
    S.compPFunctor.W :=
  WType.mk ⟨a, fun k => (ch k).1⟩ fun
    | Sum.inl d => rsW d
    | Sum.inr ⟨k, p⟩ => (ch k).2 p

mutual
/-- The nested type into the W-type of the composite polynomial. -/
def toWc : S.T → S.compPFunctor.W
  | .node a rs ns => compNode a (fun d => toWc (rs d)) fun k =>
    ContainerFamily.treeEquiv _ _ (toWcAux (ns k))
/-- A container applied to the nested type, mapped into the W-type of the composite. -/
def toWcAux : {j : J} → S.R.Tree S.T j → S.R.Tree S.compPFunctor.W j
  | _, .mk j c e f => .mk j c (fun x => toWc (e x)) fun b => toWcAux (f b)
end

/-- The W-type of the composite polynomial into the nested type. -/
def ofWc : S.compPFunctor.W → S.T
  | ⟨⟨a, sh⟩, g⟩ => .node a (fun d => ofWc (g (Sum.inl d))) fun k =>
    ContainerFamily.Tree.fill (sh k) fun p => ofWc (g (Sum.inr ⟨k, p⟩))

theorem toWcAux_eq_map : ∀ {j : J} (t : S.R.Tree S.T j), toWcAux t = t.map toWc
  | _, .mk j c e f => by
    rw [toWcAux, ContainerFamily.Tree.map]
    exact congrArg (ContainerFamily.Tree.mk j c _) (funext fun b => toWcAux_eq_map (f b))

mutual
theorem ofWc_toWc : ∀ t : S.T, ofWc (toWc t) = t
  | .node a rs ns => by
    rw [toWc]
    refine congrArg₂ (T.node a) (funext fun d => ofWc_toWc (rs d)) (funext fun k => ?_)
    exact (ContainerFamily.Tree.fill_contents_map ofWc (toWcAux (ns k))).trans
      (map_ofWc_toWcAux (ns k))
theorem map_ofWc_toWcAux : ∀ {j : J} (t : S.R.Tree S.T j), (toWcAux t).map ofWc = t
  | _, .mk j c e f => by
    rw [toWcAux, ContainerFamily.Tree.map]
    exact congrArg₂ (ContainerFamily.Tree.mk j c) (funext fun x => ofWc_toWc (e x))
      (funext fun b => map_ofWc_toWcAux (f b))
end

theorem toWc_ofWc : ∀ w : S.compPFunctor.W, toWc (ofWc w) = w
  | ⟨⟨a, sh⟩, g⟩ => by
    have h₁ : toWc (ofWc ⟨⟨a, sh⟩, g⟩) = compNode a (fun d => toWc (ofWc (g (Sum.inl d))))
        (fun k => ⟨(toWcAux (ContainerFamily.Tree.fill (sh k) fun p =>
            ofWc (g (Sum.inr ⟨k, p⟩)))).shape,
          (toWcAux (ContainerFamily.Tree.fill (sh k) fun p =>
            ofWc (g (Sum.inr ⟨k, p⟩)))).contents⟩) := by
      rw [ofWc, toWc]
      rfl
    have h₂ : (⟨⟨a, sh⟩, g⟩ : S.compPFunctor.W) = compNode a (fun d => g (Sum.inl d))
        (fun k => ⟨sh k, fun p => g (Sum.inr ⟨k, p⟩)⟩) := by
      exact congrArg (WType.mk (β := S.compPFunctor.B) ⟨a, sh⟩)
        (funext fun b => by rcases b with d | ⟨k, p⟩ <;> rfl)
    rw [h₁, h₂]
    congr 1
    · funext d; exact toWc_ofWc (g (Sum.inl d))
    · funext k
      exact ContainerFamily.Tree.shape_contents_of_eq_fill _ (sh k) _
        ((toWcAux_eq_map _).trans ((ContainerFamily.Tree.map_fill toWc (sh k) _).trans
          (congrArg (ContainerFamily.Tree.fill (sh k))
            (funext fun p => toWc_ofWc (g (Sum.inr ⟨k, p⟩))))))

/-- The nested type is the W-type of the composite polynomial. -/
def equivW (S : NestSig J) : S.T ≃ S.compPFunctor.W where
  toFun := toWc
  invFun := ofWc
  left_inv := ofWc_toWc
  right_inv := toWc_ofWc

/-- The W-type of the composite polynomial is the block sort of the W-type of the mutual
translation. -/
def compEquivMutual (S : NestSig J) : S.compPFunctor.W ≃ S.mutualPoly.W none :=
  S.equivW.symm.trans S.equivMutual

end NestSig

/-! ## Good algebras are the indexed W-type -/

namespace IPFunctor.W

variable {I : Type uI} {P : IPFunctor.Endo.{uI, uA, uB} I} {X : I → Type v}

/-- The fold of the indexed W-type into an algebra with constructor map `mk`. -/
def fold (mk : ∀ {i : I} (a : P.A i), ((b : P.B i a) → X (P.src i a b)) → X i) :
    {i : I} → P.W i → X i
  | _, .mk a f => mk a fun b => fold mk (f b)

/-- An algebra is good when its constructor map is injective and it satisfies the induction
principle of the indexed W-type with `Prop` motives. -/
structure IsGood (mk : ∀ {i : I} (a : P.A i), ((b : P.B i a) → X (P.src i a b)) → X i) :
    Prop where
  /-- The constructor map is injective. -/
  inj : ∀ {i : I} {a a' : P.A i} {f : (b : P.B i a) → X (P.src i a b)}
    {f' : (b : P.B i a') → X (P.src i a' b)}, mk a f = mk a' f' → a = a' ∧ HEq f f'
  /-- The induction principle. -/
  ind : ∀ (C : ∀ i, X i → Prop),
    (∀ (i : I) (a : P.A i) (f : (b : P.B i a) → X (P.src i a b)),
      (∀ b, C _ (f b)) → C i (mk a f)) → ∀ i x, C i x

variable {mk : ∀ {i : I} (a : P.A i), ((b : P.B i a) → X (P.src i a b)) → X i}

theorem fold_mk {i : I} (a : P.A i) (f : (b : P.B i a) → P.W (P.src i a b)) :
    fold mk (.mk a f) = mk a fun b => fold mk (f b) := rfl

theorem fold_injective (h : IsGood mk) {i : I} : Function.Injective (fold mk (i := i)) := by
  intro w
  induction w with
  | mk a f ih =>
    intro w' hw
    cases w' with
    | mk a' f' =>
      obtain ⟨ha, hf⟩ := h.inj hw
      subst ha
      have hf' := eq_of_heq hf
      exact congrArg (W.mk a) (funext fun b => ih b (congrFun hf' b))

theorem fold_surjective (h : IsGood mk) {i : I} : Function.Surjective (fold mk (i := i)) := by
  intro x
  refine h.ind (fun i x => ∃ w, fold mk w = x) ?_ i x
  intro i a f hf
  choose g hg using hf
  exact ⟨.mk a g, congrArg (mk a) (funext hg)⟩

/-- A good algebra is the indexed W-type. -/
noncomputable def equivOfGood (h : IsGood mk) (i : I) : P.W i ≃ X i :=
  Equiv.ofBijective (fold mk) ⟨fold_injective h, fold_surjective h⟩

section Rec

variable {Mot : ∀ i, X i → Sort w}
  (minor : ∀ {i : I} (a : P.A i) (f : (b : P.B i a) → X (P.src i a b)),
    (∀ b, Mot _ (f b)) → Mot i (mk a f))

/-- A dependent function on a good algebra satisfies the ι-equations of the recursor with
minor premise `minor`. -/
def IsRec (fX : ∀ i (x : X i), Mot i x) : Prop :=
  ∀ (i : I) (a : P.A i) (f : (b : P.B i a) → X (P.src i a b)),
    fX i (mk a f) = minor a f fun b => fX _ (f b)

/-- The recursor of the indexed W-type with the motive and minor premise transported along the
fold. -/
noncomputable def recFold : ∀ {i : I} (w : P.W i), Mot i (fold mk w) :=
  @W.rec _ _ (fun i w => Mot i (fold mk w)) fun a f ih => minor a (fun b => fold mk (f b)) ih

/-- On a good algebra, a function with the ι-equations is the recursor of the W-type along the
fold. -/
theorem rec_corr {fX : ∀ i (x : X i), Mot i x} (hf : IsRec minor fX) {i : I} (w : P.W i) :
    fX i (fold mk w) = recFold minor w := by
  induction w with
  | mk a f ih =>
    exact (hf _ a _).trans (congrArg (minor a _) (funext ih))

/-- On a good algebra, the functions with the ι-equations agree. -/
theorem rec_unique (h : IsGood mk) {fX gX : ∀ i (x : X i), Mot i x} (hf : IsRec minor fX)
    (hg : IsRec minor gX) (i : I) (x : X i) : fX i x = gX i x :=
  h.ind (fun i x => fX i x = gX i x)
    (fun i a f ih => (hf i a f).trans ((congrArg (minor a f) (funext ih)).trans (hg i a f).symm))
    i x

end Rec

end IPFunctor.W

namespace NestSig

variable {J : Type uJ} {S : NestSig.{u} J} {X : Option J → Type v}
  {mk : ∀ {s : Option J} (a : S.mutualPoly.A s),
    ((b : S.mutualPoly.B s a) → X (S.mutualPoly.src s a b)) → X s}

/-- A good algebra of the mutual translation is, at the block sort, the nested type. -/
noncomputable def equivOfGood (h : IPFunctor.W.IsGood mk) : X none ≃ S.T :=
  (IPFunctor.W.equivOfGood h none).symm.trans S.equivMutual.symm

/-- A good algebra of the mutual translation is, at the sort `some j`, container `j` applied to
the nested type. -/
noncomputable def equivOfGoodAux (h : IPFunctor.W.IsGood mk) (j : J) :
    X (some j) ≃ S.R.Tree S.T j :=
  (IPFunctor.W.equivOfGood h (some j)).symm.trans (S.equivMutualAux j).symm

end NestSig

namespace NestSig

variable {J : Type uJ} {S : NestSig.{u} J} {X : Option J → Type v}
  {mk : ∀ {s : Option J} (a : S.mutualPoly.A s),
    ((b : S.mutualPoly.B s a) → X (S.mutualPoly.src s a b)) → X s}
  {C : Option J → Sort w}
  (minor : ∀ {s : Option J} (a : S.mutualPoly.A s)
    (f : (b : S.mutualPoly.B s a) → X (S.mutualPoly.src s a b)),
    (∀ b, (fun s (_ : X s) => C s) _ (f b)) → (fun s (_ : X s) => C s) s (mk a f))

/-- The recursor of the nested type with the minor premises of an algebra of the mutual
translation, applied to the images of the children under the fold. -/
noncomputable abbrev recAlg : (t : S.T) → C none :=
  T.rec (motive_1 := fun _ => C none) (motive_2 := fun j _ => C (some j))
    (fun a rs ns ihr ihn => minor (s := none) a
      (fun b => IPFunctor.W.fold mk (match b with
        | Sum.inl d => toW (rs d)
        | Sum.inr k => toWAux (ns k)))
      fun b => match b with
        | Sum.inl d => ihr d
        | Sum.inr k => ihn k)
    (fun j c e f ihe ihf => minor (s := some j) c
      (fun b => IPFunctor.W.fold mk (match b with
        | Sum.inl x => toW (e x)
        | Sum.inr b => toWAux (f b)))
      fun b => match b with
        | Sum.inl x => ihe x
        | Sum.inr b => ihf b)

/-- `recAlg` at the containers. -/
noncomputable abbrev recAlgAux : {j : J} → (t : S.R.Tree S.T j) → C (some j) :=
  T.rec_1 (motive_1 := fun _ => C none) (motive_2 := fun j _ => C (some j))
    (fun a rs ns ihr ihn => minor (s := none) a
      (fun b => IPFunctor.W.fold mk (match b with
        | Sum.inl d => toW (rs d)
        | Sum.inr k => toWAux (ns k)))
      fun b => match b with
        | Sum.inl d => ihr d
        | Sum.inr k => ihn k)
    (fun j c e f ihe ihf => minor (s := some j) c
      (fun b => IPFunctor.W.fold mk (match b with
        | Sum.inl x => toW (e x)
        | Sum.inr b => toWAux (f b)))
      fun b => match b with
        | Sum.inl x => ihe x
        | Sum.inr b => ihf b)

mutual
/-- A function on an algebra of the mutual translation with the ι-equations is, along the fold
and `toW`, the recursor `T.rec` of the nested type. -/
theorem rec_fold_toW {fX : ∀ s, X s → C s}
    (hf : IPFunctor.W.IsRec (mk := mk) (Mot := fun s _ => C s) minor fX) :
    ∀ t : S.T, fX none (IPFunctor.W.fold mk (toW t)) = recAlg (mk := mk) minor t
  | .node a rs ns => by
    rw [toW_node]
    refine (hf none a _).trans (congrArg (minor (s := none) a _) (funext fun b => ?_))
    rcases b with d | k
    · exact rec_fold_toW hf (rs d)
    · exact rec_fold_toWAux hf (ns k)
/-- `rec_fold_toW` at the containers. -/
theorem rec_fold_toWAux {fX : ∀ s, X s → C s}
    (hf : IPFunctor.W.IsRec (mk := mk) (Mot := fun s _ => C s) minor fX) :
    ∀ {j : J} (t : S.R.Tree S.T j),
      fX (some j) (IPFunctor.W.fold mk (toWAux t)) = recAlgAux (mk := mk) minor t
  | _, .mk j c e f => by
    rw [toWAux_mk]
    refine (hf (some j) c _).trans (congrArg (minor (s := some j) c _) (funext fun b => ?_))
    rcases b with x | b
    · exact rec_fold_toW hf (e x)
    · exact rec_fold_toWAux hf (f b)
end

end NestSig

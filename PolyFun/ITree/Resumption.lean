/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.ITree.Sim.Facts
public import PolyFun.PFunctor.Free.Resumption

/-!
# Resumptions as the tau-free fragment of interaction trees

A resumption `PFunctor.Resumption p β` is a possibly infinite tree of visible queries and return
leaves, with no silent steps. Every resumption embeds into `ITree p β` without inserting silent
steps. The image of the embedding is exactly the set of tau-free trees: the trees in which no
silent step is reachable. The greatest such invariant accepts pure leaves and accepts query
nodes when all their answer branches stay in the invariant. This file gives the embedding, its
inverse on tau-free trees, and the resulting equivalence.

## Main definitions

* `PFunctor.Resumption.toITree`: embeds a resumption as an interaction tree without silent steps.
* `ITree.TauFree`: a tree is tau-free if no silent step is reachable from its root. It admits
  infinite trees of visible queries.
* `PFunctor.Resumption.ofTauFreeITree`: reads a tau-free tree back as a resumption.
* `PFunctor.Resumption.equivTauFreeITree`: resumptions are equivalent to tau-free interaction
  trees.

## Main statements

* `PFunctor.Resumption.toITree_tauFree`: the embedding of a resumption is tau-free.
* `PFunctor.Resumption.toITree_bind`: the embedding commutes with `bind`.
* `PFunctor.Resumption.toITree_injective`: the embedding is injective.
-/

@[expose] public section

universe uA uB uA₂ uB₂ uα uβ uγ uX

namespace PFunctor.Resumption

variable {p : PFunctor.{uA, uB}} {q : PFunctor.{uA₂, uB₂}}
  {α : Type uα} {β : Type uβ} {γ : Type uγ}

/-! ## Embedding into interaction trees -/

/-- One-step ITree coalgebra corresponding to a resumption return/query view. -/
def toITreeStep (computation : Resumption p β) : (ITree.ViewPoly p β).Obj (Resumption p β) :=
  match dest computation with
  | Sum.inl value => .mk (.pure value) PEmpty.elim
  | Sum.inr ⟨position, next⟩ => .mk (.query position) next

/-- Embed a resumption as an interaction tree without inserting tau steps. -/
def toITree (computation : Resumption p β) : ITree p β :=
  ITree.corec toITreeStep computation

@[simp] theorem shape'_toITree (computation : Resumption p β) :
    ITree.shape' (toITree computation) =
      match dest computation with
      | Sum.inl value => .mk (.pure value) PEmpty.elim
      | Sum.inr ⟨position, next⟩ =>
          .mk (.query position) (fun direction => toITree (next direction)) := by
  rw [toITree, ITree.shape'_corec_apply, toITreeStep]
  rcases dest computation with value | ⟨position, next⟩
  · exact PFunctor.Obj.ext rfl (heq_of_eq (funext fun direction => direction.elim))
  · rfl

@[simp] theorem toITree_pure (value : β) : toITree (pure (p := p) value) = ITree.pure value :=
  ITree.eq_pure_of_dest (shape'_toITree _)

@[simp] theorem toITree_query (position : p.A) (next : p.B position → Resumption p β) :
    toITree (query position next) =
      ITree.query position (fun direction => toITree (next direction)) :=
  ITree.eq_query_of_dest (shape'_toITree _)

/-- Embedding a sequence agrees with sequencing the embedded tree and continuations. -/
theorem toITree_bind (computation : Resumption p α) (k : α → Resumption p β) :
    toITree (bind computation k) =
      ITree.bind (toITree computation) (fun value => toITree (k value)) := by
  refine ITree.bisim_of_step (fun source => toITree (bind source k))
    (fun source => ITree.bind (toITree source) fun value => toITree (k value)) ?_ computation
  intro source
  rcases h : dest source with value | ⟨position, next⟩
  · obtain rfl : source = pure value := eq_of_dest_eq h
    simp only [pure_bind, toITree_pure, ITree.bind_pure_left]
    exact .refl _
  · obtain rfl : source = query position next := eq_of_dest_eq h
    simp only [bind_query, toITree_query, ITree.bind_query]
    exact .query position next

@[simp] theorem toITree_map (f : α → β) (computation : Resumption p α) :
    toITree (map f computation) = ITree.map f (toITree computation) := by
  simp only [map, ITree.map, toITree_bind, toITree_pure]

@[simp] theorem toITree_mapLens (lens : Lens p q) (computation : Resumption p β) :
    toITree (mapLens lens computation) = ITree.mapSpec lens (toITree computation) := by
  refine ITree.bisim_of_step (fun source => toITree (mapLens lens source))
    (fun source => ITree.mapSpec lens (toITree source)) ?_ computation
  intro source
  rcases h : dest source with value | ⟨position, next⟩
  · obtain rfl : source = pure value := eq_of_dest_eq h
    simp only [mapLens_pure, toITree_pure, ITree.mapSpec_pure]
    exact .refl _
  · obtain rfl : source = query position next := eq_of_dest_eq h
    simp only [mapLens_query, toITree_query, ITree.mapSpec_query]
    exact .query (lens.toFunA position) fun direction => next (lens.toFunB position direction)

/-- The tau-free embedding is the canonical lift from `Resumption p` to `ITree p`. Composed with
the lift from `FreeM p`, it embeds finite programs as `FreeM.toITree`. -/
instance : MonadLift (Resumption p) (_root_.ITree p) where
  monadLift := toITree

/-- The tau-free embedding is a lawful monad lift: it preserves `pure` and `bind`. -/
instance : LawfulMonadLift (Resumption p) (_root_.ITree p) where
  monadLift_pure := toITree_pure
  monadLift_bind := toITree_bind

@[simp] theorem monadLift_eq_toITree (computation : Resumption p β) :
    (monadLift computation : _root_.ITree p β) = toITree computation := rfl

/-! ## The tau-free greatest invariant -/

end PFunctor.Resumption

namespace ITree

variable {p : PFunctor.{uA, uB}} {β : Type uβ}

/-- One layer of the tau-free invariant. Pure nodes are accepted, step nodes
are rejected, and every continuation of a query must satisfy `R`. -/
def TauFreeF (R : _root_.ITree p β → Prop) (tree : _root_.ITree p β) : Prop :=
  match shape' tree with
  | .mk (.pure _) _ => True
  | .mk .step _ => False
  | .mk (.query _) next => ∀ direction, R (next direction)

theorem TauFreeF.mono {R S : _root_.ITree p β → Prop} (hRS : ∀ {tree}, R tree → S tree)
    {tree : _root_.ITree p β} (h : TauFreeF R tree) : TauFreeF S tree := by
  induction tree using shape_cases with
  | pure => trivial
  | step => exact h
  | query => exact fun direction => hRS (h direction)

/-- Greatest postfixed point of `TauFreeF`. This admits infinite visible-query
trees while ruling out a tau at every recursively reachable query child. -/
def TauFree (tree : _root_.ITree p β) : Prop :=
  ∃ R : _root_.ITree p β → Prop,
    (∀ {current}, R current → TauFreeF R current) ∧ R tree

/-- Coinduction into the tau-free greatest invariant. -/
theorem TauFree.coinduct (R : _root_.ITree p β → Prop)
    (closed : ∀ {tree}, R tree → TauFreeF R tree)
    {tree : _root_.ITree p β} (h : R tree) : TauFree tree :=
  ⟨R, closed, h⟩

/-- Unfold one layer of the tau-free greatest invariant. -/
theorem TauFree.unfold {tree : _root_.ITree p β} (h : TauFree tree) : TauFreeF TauFree tree :=
  let ⟨R, closed, htree⟩ := h
  (closed htree).mono fun hcurrent => ⟨R, closed, hcurrent⟩

/-- Fold one tau-free layer into the greatest invariant. -/
theorem TauFree.fold {tree : _root_.ITree p β} (h : TauFreeF TauFree tree) : TauFree tree :=
  .coinduct (TauFreeF TauFree) (.mono TauFree.unfold) h

@[simp] theorem tauFree_pure (value : β) : TauFree (ITree.pure (F := p) value) :=
  .fold trivial

@[simp] theorem tauFree_query (position : p.A) (next : p.B position → _root_.ITree p β) :
    TauFree (ITree.query position next) ↔ ∀ direction, TauFree (next direction) :=
  ⟨TauFree.unfold, fun h => .fold h⟩

theorem not_tauFree_step (tree : _root_.ITree p β) : ¬ TauFree (ITree.step tree) :=
  TauFree.unfold

/-- A tau-free tree observed as a query has tau-free children. -/
theorem TauFree.of_shape'_query {tree : _root_.ITree p β} {position : p.A}
    {next : p.B position → _root_.ITree p β} (hshape : shape' tree = .mk (.query position) next)
    (h : TauFree tree) : ∀ direction, TauFree (next direction) := by
  simpa only [TauFreeF, hshape] using h.unfold

/-- A tau-free tree cannot be observed as a silent step. -/
theorem TauFree.not_of_shape'_step {tree : _root_.ITree p β} {next : PUnit → _root_.ITree p β}
    (hshape : shape' tree = .mk .step next) (h : TauFree tree) : False := by
  simpa only [TauFreeF, hshape] using h.unfold

end ITree

/-! ## Exact image and inverse -/

namespace PFunctor.Resumption

variable {p : PFunctor.{uA, uB}} {q : PFunctor.{uA₂, uB₂}}
  {α : Type uα} {β : Type uβ} {γ : Type uγ}

/-- The embedding of a resumption has no reachable silent steps. -/
@[simp] theorem toITree_tauFree (computation : Resumption p β) :
    ITree.TauFree (toITree computation) := by
  refine ITree.TauFree.coinduct (fun tree => ∃ source : Resumption p β, toITree source = tree) ?_
    ⟨computation, rfl⟩
  rintro _ ⟨source, rfl⟩
  rw [ITree.TauFreeF, shape'_toITree]
  rcases dest source with value | ⟨position, next⟩
  · trivial
  · exact fun direction => ⟨next direction, rfl⟩

/-- The proof carried by one tau-free observation. -/
def TauFreeLayer (observed : (ITree.ViewPoly p β).Obj (_root_.ITree p β)) : Prop :=
  match observed with
  | .mk (.pure _) _ => True
  | .mk .step _ => False
  | .mk (.query _) next => ∀ direction, ITree.TauFree (next direction)

/-- Package a tau-free tree's observation with its one-layer invariant. -/
def tauFreeHead (state : {tree : _root_.ITree p β // ITree.TauFree tree}) :
    Σ' observed : (ITree.ViewPoly p β).Obj (_root_.ITree p β), TauFreeLayer observed :=
  ⟨ITree.shape' state.val, state.property.unfold⟩

/-- Decode a proof-carrying tau-free observation into a resumption layer. -/
def ofTauFreeHead
    (head : Σ' observed : (ITree.ViewPoly p β).Obj (_root_.ITree p β), TauFreeLayer observed) :
    β ⊕ p.Obj {tree : _root_.ITree p β // ITree.TauFree tree} :=
  match head with
  | ⟨(.mk (.pure value) _), _⟩ => Sum.inl value
  | ⟨(.mk .step _), impossible⟩ => False.elim impossible
  | ⟨(.mk (.query position) next), layer⟩ =>
      Sum.inr ⟨position, fun direction => ⟨next direction, layer direction⟩⟩

/-- Coalgebraic inverse for removing the impossible tau case from a tau-free
interaction tree. All observable data comes from `shape'`; the proof is used
only to reject tau and certify query children. The proof-carrying subtype makes
the inverse constructive: its impossible tau case is eliminated by
`False.elim`. -/
def ofTauFreeStep (state : {tree : _root_.ITree p β // ITree.TauFree tree}) :
    β ⊕ p.Obj {tree : _root_.ITree p β // ITree.TauFree tree} :=
  ofTauFreeHead (tauFreeHead state)

/-- Remove the impossible tau case from a tau-free interaction tree. -/
def ofTauFreeITree (state : {tree : _root_.ITree p β // ITree.TauFree tree}) : Resumption p β :=
  corec ofTauFreeStep state

theorem ofTauFreeStep_of_shape'_pure
    (state : {tree : _root_.ITree p β // ITree.TauFree tree}) (value : β)
    (next : PEmpty → _root_.ITree p β)
    (hshape : ITree.shape' state.val = .mk (.pure value) next) :
    ofTauFreeStep state = Sum.inl value :=
  congrArg ofTauFreeHead (a₁ := tauFreeHead state) (a₂ := ⟨.mk (.pure value) next, trivial⟩)
    (PSigma.ext hshape (proof_irrel_heq _ _))

theorem ofTauFreeStep_of_shape'_query
    (state : {tree : _root_.ITree p β // ITree.TauFree tree}) (position : p.A)
    (next : p.B position → _root_.ITree p β)
    (hshape : ITree.shape' state.val = .mk (.query position) next) :
    ofTauFreeStep state = Sum.inr ⟨position, fun direction =>
      ⟨next direction, state.property.of_shape'_query hshape direction⟩⟩ :=
  congrArg ofTauFreeHead (a₁ := tauFreeHead state)
    (a₂ := ⟨.mk (.query position) next, state.property.of_shape'_query hshape⟩)
    (PSigma.ext hshape (proof_irrel_heq _ _))

@[simp] theorem dest_ofTauFreeITree
    (state : {tree : _root_.ITree p β // ITree.TauFree tree}) :
    dest (ofTauFreeITree state) =
      Sum.map (fun value : β => value) (p.map ofTauFreeITree) (ofTauFreeStep state) :=
  dest_corec ofTauFreeStep state

/-- Converting a tau-free tree to a resumption and back recovers the original tree. -/
theorem toITree_ofTauFreeITree
    (state : {tree : _root_.ITree p β // ITree.TauFree tree}) :
    toITree (ofTauFreeITree state) = state.val := by
  refine ITree.bisim_of_step (fun current => toITree (ofTauFreeITree current)) Subtype.val ?_ state
  rintro ⟨tree, h⟩
  induction tree using ITree.shape_cases with
  | pure value =>
      have hpure : ofTauFreeITree ⟨ITree.pure value, h⟩ = pure value :=
        eq_of_dest_eq (dest_ofTauFreeITree _)
      rw [hpure, toITree_pure]
      exact .refl _
  | step tree => exact (ITree.not_tauFree_step tree h).elim
  | query position next =>
      let child (direction : p.B position) : {tree : _root_.ITree p β // ITree.TauFree tree} :=
        ⟨next direction, (ITree.tauFree_query position next).1 h direction⟩
      have hquery : ofTauFreeITree ⟨ITree.query position next, h⟩ =
          query position fun direction => ofTauFreeITree (child direction) :=
        eq_of_dest_eq (dest_ofTauFreeITree _)
      rw [hquery, toITree_query]
      exact .query position child

/-- Removing tau from an embedded resumption recovers that resumption. -/
theorem ofTauFreeITree_toITree (computation : Resumption p β) :
    ofTauFreeITree ⟨toITree computation, toITree_tauFree computation⟩ = computation := by
  refine bisim (fun left right => left = ofTauFreeITree ⟨toITree right, toITree_tauFree right⟩)
    ?_ rfl
  rintro _ source rfl
  rcases h : dest source with value | ⟨position, next⟩
  · obtain rfl : source = pure value := eq_of_dest_eq h
    exact .pure value (dest_ofTauFreeITree _) h
  · obtain rfl : source = query position next := eq_of_dest_eq h
    exact .query position _ next (dest_ofTauFreeITree _) h fun _ => rfl

/-- Resumptions are exactly the tau-free interaction trees. -/
def equivTauFreeITree :
    Resumption p β ≃ {tree : _root_.ITree p β // ITree.TauFree tree} where
  toFun computation := ⟨toITree computation, toITree_tauFree computation⟩
  invFun := ofTauFreeITree
  left_inv := ofTauFreeITree_toITree
  right_inv state := Subtype.ext (toITree_ofTauFreeITree state)

/-- Equal embedded interaction trees come from equal resumptions. -/
theorem toITree_injective : Function.Injective (toITree (p := p) (β := β)) :=
  fun _ _ h => equivTauFreeITree.injective (Subtype.ext h)

end PFunctor.Resumption
